"""Compare the exports locally on trusted inputs, outside Palomar's hosted verifier."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from project import (
    AXIOMS,
    CONFIG,
    LEAN,
    TARGETS,
    VERIFY,
    check_dependencies,
    environment,
)


def run(tools, out):
    check_dependencies()
    env = environment()
    env["LEAN_PATH"] = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN, env=env, text=True
    ).strip()
    judge = tools / "comparator/.lake/build/bin/judgeFiles"
    export = tools / "lean4export/.lake/build/bin/lean4export"
    nano = tools / "nanoda_lib/target/release/nanoda_bin"
    out.mkdir(parents=True)
    (out / "config.json").write_bytes((LEAN / "comparator.json").read_bytes())

    def invoke(command, name, *, combine=False):
        with (out / name).open("xb") as f:
            subprocess.run(
                command,
                cwd=out,
                env=env,
                check=True,
                stdout=f,
                stderr=subprocess.STDOUT if combine else None,
            )

    if set(CONFIG["permitted_axioms"]) != AXIOMS:
        raise ValueError("unexpected Comparator axiom policy")
    invoke([judge, "targets"], "targets.txt")
    names = (out / "targets.txt").read_text().splitlines()
    if not set(TARGETS).issubset(names):
        raise ValueError("incomplete export")
    hashes = {}
    for key in ("challenge", "solution"):
        file = key + ".ndjson"
        invoke([export, CONFIG[key + "_module"], "--", *names], file)
        with (out / file).open("rb") as f:
            hashes[file] = hashlib.file_digest(f, "sha256").hexdigest()
        print(f"Exported {key}", flush=True)

    invoke([judge, "challenge.ndjson", "solution.ndjson"], "comparator.txt")
    log = (out / "comparator.txt").read_text()
    if "Comparator verified" not in log or "Lean default kernel accepts" not in log:
        raise ValueError("missing Comparator or kernel result")
    print(log, flush=True)
    prefix = Path(
        subprocess.check_output(["lean", "--print-prefix"], env=env, text=True).strip()
    )
    invoke(
        [prefix / "bin/con-ron", "--jobs=2", "--verified", "solution.ndjson"],
        "con-ron.txt",
        combine=True,
    )
    verdict = (out / "con-ron.txt").read_text()
    accepted = re.search(
        r"^con-ron: accepted ([1-9]\d*) declarations \(--verified\)$", verdict, re.M
    )
    if not accepted:
        raise ValueError("con-ron did not accept the solution in verified mode")
    print(accepted[0], flush=True)
    config = json.loads((VERIFY / "nanoda.json").read_text())
    if (
        set(config["permitted_axioms"]) != AXIOMS
        or not config["unpermitted_axiom_hard_error"]
    ):
        raise ValueError("unexpected Nanoda axiom policy")
    config["pp_declars"] = TARGETS
    (out / "nanoda.json").write_text(json.dumps(config))
    invoke([nano, "nanoda.json"], "nanoda.txt")
    result = (out / "nanoda.txt").read_text()
    checked = re.search(
        r"^Checked ([1-9]\d*) declarations with no errors$", result, re.M
    )
    if not checked or any(name not in result for name in TARGETS):
        raise ValueError("Nanoda did not confirm all targets")
    summary = dict(
        targets=TARGETS,
        sha256=hashes,
        comparator_output=log.splitlines(),
        con_ron_verified=int(accepted[1]),
        nanoda=int(checked[1]),
    )
    (out / "replay.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(checked[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    run(args.tools.resolve(), args.out.resolve())
