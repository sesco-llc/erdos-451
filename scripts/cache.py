"""Fetch cache files for the exact Mathlib imports used by both modules."""

import subprocess

import project


if __name__ == "__main__":
    imports = {
        m
        for p in project.sources().values()
        for m in project.IMPORT.findall(p.read_text())
        if m.startswith("Mathlib.")
    }
    subprocess.run(
        ["lake", "exe", "cache", "get", *sorted(imports)],
        cwd=project.LEAN,
        env=project.environment(),
        check=True,
    )
    project.check_dependencies()
