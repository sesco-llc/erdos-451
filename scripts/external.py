"""Compare public statements and replay solution exports in an independent kernel."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

import build
import benchmark

VERIFY = build.ROOT / "verification"
CASES = json.loads((VERIFY / "cases.json").read_text())
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
NANODA_ONLY = {"original"}


def specification(case):
    if case != "base":
        return (VERIFY / "specs" / case / "Challenge.lean.txt").read_text()
    raw = (VERIFY / "upstream/451.lean.txt").read_text()
    statement = raw[raw.index("theorem erdos_451.upper_bound :") :].split("  sorry", 1)[
        0
    ]
    return (
        "import Erdos451.Problem\nimport Mathlib.Analysis.SpecialFunctions.Exp\n"
        "namespace Erdos451\n" + statement + "  sorry\nend Erdos451\n"
    )


def run(case, tools, proofs, dest, env, phase):
    info = CASES[case]
    dest = dest / case
    compare = case not in NANODA_ONLY
    judge = tools / "comparator/.lake/build/bin/judgeFiles"
    export = tools / "lean4export/.lake/build/bin/lean4export"
    nano = tools / "nanoda_lib/target/release/nanoda_bin"
    targets = info["targets"]
    config = dict(
        challenge_module="Challenge",
        solution_module=info["module"],
        theorem_names=targets,
        permitted_axioms=AXIOMS,
    )
    config_text = json.dumps(config, indent=2)
    start = time.monotonic()

    def invoke(command, cwd=dest, lib=None, out=None):
        e = env.copy()
        if lib:
            e["LEAN_PATH"] = str(lib) + os.pathsep + env["LEAN_PATH"]
        if out:
            with (dest / out).open("xb") as f:
                subprocess.run(command, cwd=cwd, env=e, check=True, stdout=f)
        else:
            subprocess.run(command, cwd=cwd, env=e, check=True)

    if phase != "solutions":
        dest.mkdir(parents=True)
        (dest / "config.json").write_text(config_text)
        if compare:
            challenge = dest / "spec"
            (challenge / "Erdos451").mkdir(parents=True)
            api = benchmark.make_api()
            (challenge / "Erdos451/Problem.lean").write_text(api)
            (challenge / "Challenge.lean").write_text(specification(case))
            invoke(
                [
                    "lean",
                    "-j1",
                    "-DwarningAsError=true",
                    "-o",
                    "Erdos451/Problem.olean",
                    "Erdos451/Problem.lean",
                ],
                challenge,
                challenge,
            )
            invoke(
                ["lean", "-j1", "-o", "Challenge.olean", "Challenge.lean"],
                challenge,
                challenge,
                "spec.log",
            )
            invoke([judge, "targets"], out="targets.txt")
            names = (dest / "targets.txt").read_text().splitlines()
            invoke(
                [export, "Challenge", "--", *names],
                challenge,
                challenge,
                "challenge.ndjson",
            )
        print(f"Prepared {case} in {time.monotonic() - start:.1f}s", flush=True)
    if phase == "specs":
        return

    if (dest / "config.json").read_text() != config_text:
        raise ValueError("comparison configuration changed")
    lib = proofs / info["project"]
    names = (dest / "targets.txt").read_text().splitlines() if compare else targets
    if not set(targets).issubset(names):
        raise ValueError("missing targets")
    invoke([export, info["module"], "--", *names], lib=lib, out="solution.ndjson")
    config = json.loads((VERIFY / "nanoda.json").read_text())
    if (
        config["permitted_axioms"] != AXIOMS
        or not config["unpermitted_axiom_hard_error"]
    ):
        raise ValueError("invalid axiom policy")
    config["pp_declars"] = targets
    (dest / "nanoda.json").write_text(json.dumps(config))
    invoke([nano, "nanoda.json"], out="nanoda.txt")
    result = (dest / "nanoda.txt").read_text()
    checked = re.search(
        r"^Checked ([1-9]\d*) declarations with no errors$", result, re.M
    )
    if not checked or any(name not in result for name in targets):
        raise ValueError(f"Nanoda did not confirm all targets in {case}")
    if compare:
        invoke([judge, "challenge.ndjson", "solution.ndjson"], out="comparator.txt")
        if "Comparator verified" not in (dest / "comparator.txt").read_text():
            raise ValueError("missing Comparator result")
    digests = {}
    for f in sorted(dest.glob("*.ndjson")):
        with f.open("rb") as stream:
            digests[f.name] = hashlib.file_digest(stream, "sha256").hexdigest()
    summary = dict(
        case=case,
        nanoda=int(checked[1]),
        comparator=compare,
        sha256=digests,
        seconds=round(time.monotonic() - start, 1),
    )
    (dest / "result.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(summary, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools", type=Path)
    parser.add_argument("proofs", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--phase", choices=["specs", "solutions", "all"], default="all")
    parser.add_argument("--cases", nargs="+", choices=CASES, default=list(CASES))
    args = parser.parse_args()
    env = build.dependencies()
    for case in args.cases:
        run(
            case,
            args.tools.resolve(),
            args.proofs.resolve(),
            args.out.resolve(),
            env,
            args.phase,
        )
