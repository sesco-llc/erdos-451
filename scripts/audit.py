"""Query the compiled Lean sources and check declaration-level proof dependencies."""

import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess
import tempfile

import project

REPORT = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)
INPUTS = [
    "OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound",
    "OAI.NumberTheory.ABC.Effective.one_target",
]
AUDITS = ["Audit451", "AuditOriginal", "Refined.Audit"]
DEFINITIONS = ["primeWindow", "block", "Admissible", "least", "Original"]


def parse(text, expected):
    reports = []
    for name, raw in REPORT.findall(" ".join(text.split())):
        axioms = [x.strip() for x in raw.split(",") if x.strip()]
        if set(axioms) - project.AXIOMS:
            raise ValueError(f"unexpected axioms: {name} {axioms}")
        reports.append((name, ",".join(axioms)))
    counts = Counter(x for x, _ in reports)
    if counts != Counter(expected):
        raise ValueError(
            f"missing or extra audit entries: {set(expected) ^ set(counts)}"
        )
    return reports


def dependency_query(modules):
    text = (project.VERIFY / "Dependencies.lean.txt").read_text()
    roots = sorted({name.split(".")[0] for name in modules})
    return (
        text.replace("LOCAL_MODULE", " || ".join(f"(`{r}).isPrefixOf m" for r in roots))
        .replace("TARGET_NAMES", ", ".join("`" + t for t in project.TARGETS))
        .replace("UPSTREAM_NAMES", ", ".join("`" + t for t in INPUTS))
    )


def audit(dest):
    project.check_dependencies()
    modules = project.sources()
    checks = {}
    for name in AUDITS:
        for decl in re.findall(
            r"^#print axioms (\S+)", modules[name].read_text(), re.M
        ):
            if decl in checks:
                raise ValueError(f"duplicate check: {decl}")
            checks[decl] = name
    for decl in project.TARGETS + INPUTS:
        checks.setdefault(decl, "Solution")
    query = ["import Solution", "import Lean"]
    query.extend(f"#print Erdos451.{d}" for d in DEFINITIONS)
    query.extend(f"#check {t}" for t in project.TARGETS + INPUTS)
    query.extend(f"#print axioms {d}" for d in checks)
    query.append(dependency_query(modules))
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp) / "Audit.lean"
        source.write_text("\n".join(query) + "\n")
        run = subprocess.run(
            ["lake", "env", "lean", "-j1", "-DwarningAsError=true", str(source)],
            cwd=project.LEAN,
            env=project.environment(),
            capture_output=True,
            text=True,
        )
    if run.returncode:
        raise RuntimeError(run.stdout + run.stderr)
    reports = parse(run.stdout, list(checks))
    used = set(re.findall(r"^Used module (\S+)$", run.stdout, re.M))
    required = {
        name for name, p in modules.items() if p.is_relative_to(project.LEAN / "shared")
    } - {"Audit451", "Refined.Audit"}
    if not used.issubset(modules) or required - used or "Challenge" in used:
        raise ValueError(
            f"unexpected proof dependency report: {used - modules.keys()}, {required - used}"
        )
    dest.mkdir(parents=True)
    (dest / "signatures.txt").write_text(
        re.sub(r"^Used module \S+\n", "", run.stdout, flags=re.M)
    )
    (dest / "axioms.tsv").write_text(
        "module\tdeclaration\taxioms\n"
        + "".join(f"{checks[name]}\t{name}\t{axioms}\n" for name, axioms in reports)
    )
    print(
        f"Checked {len(reports)} axiom reports and proof dependencies on {len(required)} local modules"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", type=Path)
    audit(parser.parse_args().reports)
