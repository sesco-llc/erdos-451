"""Check this checkout locally with pinned Palomar source and metadata validators."""

import argparse
from pathlib import Path
import subprocess
import sys

import project

REVISION = "e6254aed82dfc3bace3b4a7109c2c29a1cca56e8"


def preflight(policy):
    sha = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=policy, text=True
    ).strip()
    if sha != REVISION or subprocess.check_output(
        ["git", "status", "--porcelain"], cwd=policy
    ):
        raise ValueError("use a clean PalomarSubmission checkout at " + REVISION)
    sys.path.insert(0, str(policy))
    from scripts import verify_submission as check
    from scripts.source_requirements import inspect_lean_sources
    from scripts.submission_contract import load_formalization_metadata

    base, root = project.ROOT, project.LEAN
    metadata = load_formalization_metadata(root / "formalization.yaml")
    if (
        check.repository_license_file(base) != base / "LICENSE"
        or metadata["project"]["license"] != "Apache-2.0"
    ):
        raise ValueError("unexpected license or SPDX identifier")
    toolchain = (root / "lean-toolchain").read_text().strip()
    check.supported_toolchain(toolchain)
    packages = check.manifest_packages(root)
    if not check.check_mathlib_toolchain(
        root,
        packages,
        checkout=base,
        project_toolchain=toolchain,
        project_toolchain_path="lean/lean-toolchain",
    ):
        raise ValueError("missing Mathlib dependency")
    result, errors = inspect_lean_sources(base)
    if errors:
        raise ValueError("\n".join(str(e) for e in errors))
    cfg = check.load_comparator_config(root / "comparator.json")
    search = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_SRC_PATH"],
        cwd=root,
        env=project.environment(),
        text=True,
    ).strip()
    for key in ("challenge_module", "solution_module"):
        name = cfg[key]
        path = check.resolve_module_source(name, project=root, lean_source_path=search)
        if path != root / (name + ".lean"):
            raise ValueError(f"unexpected resolution for {name}")
    print(
        f"Validated {result['files_checked']} sources and {len(cfg['theorem_names'])} targets"
    )
    print(
        "Palomar metadata, license location, toolchain and module resolution checks passed locally"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("policy", type=Path, help="pinned PalomarSubmission checkout")
    preflight(parser.parse_args().policy.resolve())
