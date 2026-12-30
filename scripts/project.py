"""Shared paths and integrity checks for the single Lean project."""

import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
VERIFY = ROOT / "verification"
CONFIG = json.loads((LEAN / "comparator.json").read_text())
TARGETS = CONFIG["theorem_names"]
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
IMPORT = re.compile(
    r"^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)", re.M
)


def sources():
    result = {}
    for folder in ("shared", "vendor"):
        base = LEAN / folder
        for p in sorted(base.rglob("*.lean")):
            name = ".".join(p.relative_to(base).with_suffix("").parts)
            if name in result:
                raise ValueError(f"duplicate Lean module: {name}")
            result[name] = p
    for name in ("Challenge", "Solution"):
        if name in result:
            raise ValueError(f"ambiguous module: {name}")
        result[name] = LEAN / (name + ".lean")
    return result


def environment():
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        env.pop(key, None)
    env["ELAN_TOOLCHAIN"] = (LEAN / "lean-toolchain").read_text().strip()
    return env


def check_dependencies():
    env = environment()
    version = subprocess.check_output(["lean", "--version"], text=True, env=env)
    if "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
        raise ValueError("unexpected Lean revision")
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    for pkg in manifest["packages"]:
        d = LEAN / ".lake/packages" / pkg["name"]
        if (
            subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=d, text=True
            ).strip()
            != pkg["rev"]
        ):
            raise ValueError(f"unexpected revision: {pkg['name']}")
        subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=d, check=True)
    mathlib = LEAN / ".lake/packages/mathlib"

    def pins(lock):
        return {
            p["name"]: (p["rev"], p["url"].removesuffix(".git"))
            for p in lock["packages"]
            if p["name"] != "mathlib"
        }

    if (mathlib / "lean-toolchain").read_text().strip() != env[
        "ELAN_TOOLCHAIN"
    ] or pins(json.loads((mathlib / "lake-manifest.json").read_text())) != pins(
        manifest
    ):
        raise ValueError("compiler or transitive dependencies differ from Mathlib")
    print("Compiler and package revisions match the pins.")
