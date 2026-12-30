"""Offline consistency checks for the Lean sources, locks, specifications and documentation."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

import build
import benchmark
import external

REVISION = "d8a83e95f2784780115951f4e26343f0de305676"
UPSTREAM = Path("verification/upstream")
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat|"
    r"unsafe|implemented_by|extern|run_tac|run_elab|run_cmd|"
    r"addDecl|mkSorry|mkSyntheticSorry|trustCompiler|setEnv)\b"
)


def without_comments(text):
    # Conservatively scan strings too. Handle nested /- ... -/ doc comments.
    depth, result = 0, []
    for line in text.splitlines():
        parts = re.split(r"(/-|-\/|--)", line)
        for p in parts:
            if p == "--" and not depth:
                break
            if p == "/-":
                depth += 1
            elif p == "-/" and depth:
                depth -= 1
            elif not depth:
                result.append(p)
        result.append("\n")
    if depth:
        raise ValueError("unterminated comment")
    return "".join(result)


def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def integrity():
    locked = set()
    for line in Path("verification/locks.sha256").read_text().splitlines():
        h, name = line.split("  ", 1)
        if name in locked or digest(name) != h:
            raise ValueError(f"lock mismatch: {name}")
        locked.add(name)
    files = set()
    for project in build.sources().values():
        for p in project.values():
            if p in files:
                continue
            files.add(p)
            if str(p.relative_to(build.ROOT)) not in locked:
                raise ValueError(f"unlocked source: {p}")
            code = without_comments(p.read_text())
            reviewed = {"Shared/GenericPoint.lean", "Tensor/Diagonal/Bound.lean"}
            if re.search(r"\b(?:elab|elab_rules)\b", code) and not any(
                str(p).endswith("/vendor/OAI/NumberTheory/Transcendence/" + e)
                for e in reviewed
            ):
                raise ValueError(f"unreviewed elaborator in {p}")
            m = FORBIDDEN.search(code)
            if m:
                raise ValueError(f"suspicious token {m[0]} in {p}")
    tracked = subprocess.check_output(["git", "ls-files", "-z"], text=True).split("\0")
    expected_locks = {
        name
        for name in tracked
        if name.startswith(("lean/", "scripts/", "verification/"))
        and name != "verification/locks.sha256"
    }
    if locked != expected_locks:
        raise ValueError(f"SHA-256 ledger differs from Git: {locked ^ expected_locks}")
    if {str(p.relative_to(build.ROOT)) for p in files} != {
        p for p in tracked if p.endswith(".lean")
    }:
        raise ValueError("project membership differs from Git")
    if any(
        p.endswith((".pdf", ".tex", ".zip", ".olean", ".ir", ".ndjson"))
        or ".lake/" in p
        for p in tracked
    ):
        raise ValueError("unexpected generated file or manuscript")
    roots = {"base": ["Audit451", "AuditOriginal"], "refined": ["Refined.Audit"]}
    for g, modules in build.sources().items():
        todo = roots[g].copy()
        used = set()
        while todo:
            name = todo.pop()
            if name not in used:
                used.add(name)
                todo.extend(
                    n
                    for n in build.IMPORT.findall(modules[name].read_text())
                    if n.split(".")[0] not in build.LIBS
                )
        if used != modules.keys():
            raise ValueError(f"unused modules in {g}: {modules.keys() - used}")
    graph, _ = build.plan(build.PROJECTS)
    print(
        f"{len(files)} Lean sources, {len(graph)} compilation units, no proof-gap tokens"
    )
    api = benchmark.make_api()
    if Path("lean/shared/Erdos451/Problem.lean").read_text() != api:
        raise ValueError("451 definitions diverge from the reference")
    patch()
    for case, info in external.CASES.items():
        if info["module"] not in build.sources()[info["project"]]:
            raise ValueError(case)
        if case not in external.NANODA_ONLY:
            spec = external.specification(case)
            if spec.count("sorry") != len(info["targets"]):
                raise ValueError(
                    f"unexpected number of specification placeholders: {case}"
                )
    for name in tracked:
        if name.endswith(".md"):
            for url in re.findall(r"\]\(([^)]+)\)", Path(name).read_text()):
                if (
                    not url.startswith(("https://", "#"))
                    and not (Path(name).parent / url.split("#")[0]).exists()
                ):
                    raise ValueError(f"broken link in {name}: {url}")
    print(
        "SHA-256, patch, benchmark extraction, comparison inputs and local links passed"
    )


def patch():
    import shutil

    edited = list(Path("lean/one-target").rglob("*.lean"))
    with tempfile.TemporaryDirectory() as tmp:
        for p in edited:
            rel = p.relative_to("lean/one-target")
            (Path(tmp) / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(Path("lean/vendor") / rel, Path(tmp) / rel)
        subprocess.run(
            [
                "patch",
                "--batch",
                "-p1",
                "-i",
                str((UPSTREAM / "one_target.patch").resolve()),
            ],
            cwd=tmp,
            check=True,
        )
        for p in edited:
            rel = p.relative_to("lean/one-target")
            if p.read_bytes().split(b"\n", 2)[2] != (Path(tmp) / rel).read_bytes():
                raise ValueError(f"one-target patch mismatch: {rel}")


def archive_check(archive):
    prefix = f"math-{REVISION}/lean/"
    vendor = Path("lean/vendor")
    wanted = {prefix + str(p.relative_to(vendor)): p for p in vendor.rglob("*.lean")}
    wanted[prefix + "LICENSE"] = UPSTREAM / "LICENSE-math"
    total = len(wanted)
    with tarfile.open(archive, "r|gz") as data:
        for entry in data:
            if entry.name in wanted:
                local = wanted.pop(entry.name)
                if (
                    not entry.isfile()
                    or data.extractfile(entry).read() != local.read_bytes()
                ):
                    raise ValueError(f"upstream mismatch: {local}")
    if wanted:
        raise ValueError(f"missing {len(wanted)} upstream files")
    print(
        f"Matched {total - 1} vendor modules and license to the archive of {REVISION}"
    )


if __name__ == "__main__":
    os.chdir(build.ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--benchmark", type=Path)
    args = parser.parse_args()
    integrity()
    if args.benchmark:
        benchmark.compare_source(args.benchmark)
    if args.archive:
        archive_check(args.archive)
