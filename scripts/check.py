"""Offline consistency checks for the Lean sources, locks, specifications and documentation."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile
import tomllib

import benchmark
import project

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


def check_graph(tracked):
    modules = project.sources()
    if {str(p.relative_to(project.ROOT)) for p in modules.values()} != {
        p for p in tracked if p.endswith(".lean")
    }:
        raise ValueError("a Lean file is missing from the Lake source roots")
    deps = {}
    for name, path in modules.items():
        src = path.read_text()
        code = without_comments(src)
        if (
            path.is_symlink()
            or not re.match(r"\s*module\s", code)
            or len(src.splitlines()) > 10000
        ):
            raise ValueError(f"invalid module: {name}")
        if name == "Challenge":
            if path.stat().st_size > 100 * 1024 or len(src.splitlines()) > 1000:
                raise ValueError("Challenge too large")
            code = code.replace(":= by sorry", "")
        if m := FORBIDDEN.search(code):
            raise ValueError(f"suspicious token {m[0]} in {name}")
        if re.search(r"\b(?:elab|elab_rules)\b", code) and not name.endswith(
            (
                ".Transcendence.Tensor.Diagonal.Bound",
                ".Transcendence.Shared.GenericPoint",
            )
        ):
            raise ValueError(f"unreviewed elaborator in {name}")
        deps[name] = set(project.IMPORT.findall(code))
    if not deps["Challenge"] or not all(
        m.startswith("Mathlib.") for m in deps["Challenge"]
    ):
        raise ValueError("Challenge must import Mathlib only")
    pending = ["Solution", "Refined.Audit", "Audit451"]
    seen = set()
    while pending:
        name = pending.pop()
        if name == "Challenge":
            raise ValueError("comparison data entered the solution graph")
        if name not in seen:
            seen.add(name)
            pending.extend(d for d in deps[name] if d in modules)
    unused = modules.keys() - seen - {"Challenge"}
    if unused:
        raise ValueError(f"unreachable modules: {sorted(unused)}")
    print(
        f"{len(modules)} modules checked, Challenge isolated from proof and audit imports"
    )


def check_statement():
    config = project.CONFIG
    if (
        set(config)
        != {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
        or config["challenge_module"] != "Challenge"
        or config["solution_module"] != "Solution"
        or set(config["permitted_axioms"]) != project.AXIOMS
    ):
        raise ValueError("invalid Comparator configuration")
    src = (project.LEAN / "Challenge.lean").read_text()
    start = "theorem erdos_451.upper_bound"
    claims = src[src.index("theorem exists_admissible") :]
    names = ["Erdos451." + n for n in re.findall(r"^theorem ([\w.]+) ", claims, re.M)]
    if (
        names != project.TARGETS
        or len(set(names)) != 11
        or src.count(":= by sorry") != len(names)
    ):
        raise ValueError("the Challenge and Comparator targets differ")
    api = benchmark.make_api()
    if (project.LEAN / "shared/Erdos451/Problem.lean").read_text() != api:
        raise ValueError("elementary API diverges from the benchmark")
    for marker in (
        "def primeWindow",
        "def block",
        "def Admissible",
        "instance (k n : ℕ)",
        "def least",
    ):
        definition = api[api.index(marker) :].split("\n\n", 1)[0]
        if definition != src[src.index(marker) :].split("\n\n", 1)[0]:
            raise ValueError(f"benchmark definition differs: {marker}")
    exists = api[api.index("theorem exists_admissible") :].split(":=")[0]
    if not claims.startswith(exists + ":= by sorry"):
        raise ValueError("the existence statement differs from the benchmark")
    ref = benchmark.REFERENCE.read_text()
    signature = ref[ref.index(start) :].split(":= by")[0]
    if not claims[claims.index(start) :].startswith(signature):
        raise ValueError("the upper bound differs from the benchmark")
    print("Benchmark API and eleven comparison targets checked")


def check_reports():
    reports = project.VERIFY / "reports"
    rows = (reports / "axioms.tsv").read_text().splitlines()
    if not rows or rows[0] != "module\tdeclaration\taxioms":
        raise ValueError("unexpected axiom report header")
    checked = set()
    for row in rows[1:]:
        _, name, axioms = row.split("\t")
        if name in checked or set(filter(None, axioms.split(","))) - project.AXIOMS:
            raise ValueError(f"invalid axiom report for {name}")
        checked.add(name)
    if missing := set(project.TARGETS) - checked:
        raise ValueError(f"missing axiom reports: {sorted(missing)}")
    replay = json.loads((reports / "replay.json").read_text())
    if (
        replay["targets"] != project.TARGETS
        or not any(
            "Lean default kernel accepts" in s for s in replay["comparator_output"]
        )
        or not any("Comparator verified" in s for s in replay["comparator_output"])
        or replay["con_ron_verified"] <= 0
        or replay["nanoda"] <= 0
    ):
        raise ValueError("incomplete replay report")
    print(f"Recorded checks cover all targets and {len(checked)} axiom queries")


def check_pins():
    lake = tomllib.loads((project.LEAN / "lakefile.toml").read_text())
    pins = json.loads((project.LEAN / "lake-manifest.json").read_text())["packages"]
    for p in pins:
        if (
            p["type"] != "git"
            or not re.fullmatch(r"[0-9a-f]{40}", p["rev"])
            or not re.fullmatch(r"https://github.com/[\w.-]+/[\w.-]+", p["url"])
        ):
            raise ValueError(f"invalid dependency pin for {p['name']}")
    (mathlib,) = [p for p in pins if p["name"] == "mathlib"]
    if lake["require"] != [
        dict(name="mathlib", git=mathlib["url"], rev=mathlib["rev"])
    ]:
        raise ValueError("unexpected direct dependencies")
    if (
        digest("LICENSE")
        != "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
    ):
        raise ValueError("unexpected Apache 2.0 license text")


def check_adaptations(archive=None):
    # Recover the upstream bytes without changing any file in the checkout.
    import shutil

    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        shutil.copytree("lean/vendor/OAI", base / "OAI")
        subprocess.run(
            [
                "git",
                "apply",
                "--reverse",
                str((UPSTREAM / "adaptations.patch").resolve()),
            ],
            cwd=tmp,
            check=True,
        )
        original = dict(
            line.split("  ", 1)[::-1]
            for line in (UPSTREAM / "oai.sha256").read_text().splitlines()
        )
        observed = {str(f.relative_to(base)): digest(f) for f in base.rglob("*.lean")}
        if original != observed:
            raise ValueError(
                "upstream sources differ after reversing the adaptation patch"
            )
        print(
            f"Reconstructed {len(original)} upstream modules and checked their hashes"
        )
        if archive:
            wanted = {f"math-{REVISION}/lean/{name}": h for name, h in original.items()}
            wanted[f"math-{REVISION}/lean/LICENSE"] = digest(UPSTREAM / "LICENSE-math")
            with tarfile.open(archive, "r|gz") as data:
                for entry in data:
                    if entry.name in wanted:
                        if not entry.isfile() or hashlib.sha256(
                            data.extractfile(entry).read()
                        ).hexdigest() != wanted.pop(entry.name):
                            raise ValueError(f"upstream mismatch: {entry.name}")
            if wanted:
                raise ValueError(f"missing {len(wanted)} upstream files")
            print("Matched OpenAI modules and license to upstream archive")


def integrity():
    tracked = set(
        subprocess.check_output(["git", "ls-files", "-z"], text=True).split("\0")
    ) - {""}
    ledger = "verification/locks.sha256"
    expected = {
        s for s in tracked if s.startswith(("lean/", "scripts/", "verification/"))
    } - {ledger}
    for line in Path(ledger).read_text().splitlines():
        h, name = line.split("  ", 1)
        if name not in expected or digest(name) != h:
            raise ValueError(f"lock mismatch: {name}")
        expected.remove(name)
    if expected:
        raise ValueError(f"files missing from ledger: {sorted(expected)}")
    for name in tracked:
        if (
            name.endswith((".tex", ".pdf", ".zip", ".olean", ".ir", ".ndjson"))
            or ".lake/" in name
        ):
            raise ValueError(f"unexpected file: {name}")
        if name.endswith(".md"):
            for url in re.findall(r"\]\(([^)]+)\)", Path(name).read_text()):
                if (
                    not url.startswith(("https://", "#"))
                    and not (Path(name).parent / url.split("#")[0]).exists()
                ):
                    raise ValueError(f"broken link in {name}: {url}")
    check_pins()
    check_statement()
    check_graph(tracked)
    check_reports()
    print("SHA-256 ledger, dependency pins, license and documentation links passed")


if __name__ == "__main__":
    os.chdir(project.ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--benchmark", type=Path)
    args = parser.parse_args()
    integrity()
    check_adaptations(args.archive)
    if args.benchmark:
        benchmark.compare_source(args.benchmark)
