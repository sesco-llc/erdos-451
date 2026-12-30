"""Validate every axiom report and print public signatures from the compiled graph."""

import argparse
import collections
import os
from pathlib import Path
import re
import subprocess

import build
import external

REPORT = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)
INPUTS = {
    "base": ["OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound"],
    "refined": ["OAI.NumberTheory.ABC.Effective.one_target"],
}
DEFINITIONS = {"base": ["Erdos451.Original"]}


def parse(text, expected):
    reports = []
    for name, raw in REPORT.findall(" ".join(text.split())):
        axioms = [x.strip() for x in raw.split(",") if x.strip()]
        if set(axioms) - set(external.AXIOMS):
            raise ValueError(f"unexpected axioms: {name} {axioms}")
        reports.append((name, ",".join(axioms)))
    if collections.Counter(x for x, _ in reports) != collections.Counter(expected):
        raise ValueError(
            f"missing or extra audit entries: {set(expected) ^ {x for x, _ in reports}}"
        )
    return reports


def dependency_query(files, targets, inputs):
    text = (external.VERIFY / "Dependencies.lean.txt").read_text()
    roots = sorted({name.split(".")[0] for name in files})
    local = " || ".join(f"(`{r}).isPrefixOf m" for r in roots)
    return (
        text.replace("LOCAL_MODULE", local)
        .replace("TARGET_NAMES", ", ".join("`" + t for t in targets))
        .replace("UPSTREAM_NAMES", ", ".join("`" + t for t in inputs))
    )


def audit(project, out, dest, env):
    files = build.sources()[project]
    rows = []
    for module, file in files.items():
        stem = out / build.path(module)
        if not stem.with_suffix(".olean").is_file():
            raise ValueError(f"missing compiled module: {stem}")
        expected = re.findall(r"^#print axioms (\S+)", file.read_text(), re.M)
        if expected:
            for name, axioms in parse(stem.with_suffix(".log").read_text(), expected):
                rows.append(f"{module}\t{name}\t{axioms}\n")
    if not rows:
        raise ValueError(f"no audits for {project}")
    cases = [c for c in external.CASES.values() if c["project"] == project]
    targets = [t for c in cases for t in c["targets"]]
    definitions = [
        "Erdos451.primeWindow",
        "Erdos451.block",
        "Erdos451.Admissible",
        "Erdos451.least",
    ]
    defs = definitions + DEFINITIONS.get(project, [])
    lines = [f"import {c['module']}" for c in cases] + ["import Lean"]
    lines += [f"#print {x}" for x in defs]
    for t in targets + INPUTS[project]:
        lines.extend([f"#check {t}", f"#print axioms {t}"])
    lines.append(dependency_query(files, targets, INPUTS[project]))
    probe = out / "Public.lean"
    probe.write_text("\n".join(lines) + "\n")
    local = dict(env, LEAN_PATH=str(out) + os.pathsep + env["LEAN_PATH"])
    run = subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", "Public.lean"],
        cwd=out,
        env=local,
        capture_output=True,
        text=True,
    )
    if run.returncode:
        raise ValueError(run.stdout + run.stderr)
    parse(run.stdout, targets + INPUTS[project])
    used = set(re.findall(r"^Used module (\S+)$", run.stdout, re.M))
    if not used or not used.issubset(files):
        raise ValueError(f"unexpected dependency report: {used - files.keys()}")
    signatures = re.sub(r"^Used module \S+\n", "", run.stdout, flags=re.M)
    dest.mkdir(exist_ok=True, parents=True)
    (dest / f"{project}.txt").write_text(signatures)
    (dest / f"{project}.tsv").write_text(
        "module\tdeclaration\taxioms\n" + "".join(rows)
    )
    print(
        f"{project}: {len(files)} modules, {len(rows)} audit entries, "
        f"{len(targets) + len(INPUTS[project])} public and upstream checks",
        flush=True,
    )

    return {files[n] for n in used}


def check_scope(projects, used):
    # The upstream library is preserved as complete modules with its imports.
    # In a single-project build, a shared module can serve the other proof.
    groups = build.sources()
    other = {
        p for g, files in groups.items() if g not in projects for p in files.values()
    }
    expected = {
        p
        for g in projects
        for name, p in groups[g].items()
        if name not in {"Audit451", "Refined.Audit"}
        and not p.is_relative_to(build.LEAN / "vendor")
    } - other
    if expected - used:
        raise ValueError(f"unused local proof modules: {sorted(expected - used)}")
    print(f"Confirmed dependencies on all {len(expected)} local proof modules in scope")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proofs", type=Path)
    parser.add_argument("reports", type=Path)
    parser.add_argument(
        "--projects", nargs="+", choices=build.PROJECTS, default=build.PROJECTS
    )
    args = parser.parse_args()
    environment = build.dependencies()
    used = set()
    for project in args.projects:
        used.update(
            audit(project, args.proofs.resolve() / project, args.reports, environment)
        )
    check_scope(args.projects, used)
