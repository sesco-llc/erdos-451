"""Fetch the pinned library cache for imports used by the selected proof graphs."""

import argparse
import os
import subprocess

import build


def populate(projects):
    graphs = build.sources()
    sources = {p for g in projects for p in graphs[g].values()}
    sources.update((build.ROOT / "verification/specs").glob("*/Challenge.lean.txt"))
    modules = {"Mathlib.Analysis.SpecialFunctions.Exp"}
    for p in sources:
        modules.update(
            m for m in build.IMPORT.findall(p.read_text()) if m.startswith("Mathlib.")
        )
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (build.LEAN / "lean-toolchain").read_text().strip()
    subprocess.run(
        ["lake", "exe", "cache", "get", *sorted(modules)],
        cwd=build.LEAN,
        env=env,
        check=True,
    )
    build.dependencies()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--projects", nargs="+", choices=build.PROJECTS, default=build.PROJECTS
    )
    populate(parser.parse_args().projects)
