"""Recover the definitions and elementary API of the benchmark problem."""

import hashlib
import pathlib
import re

SOURCE = "51bf35196b4eee1f3afeadc134ca2c47dd4ce49069aa2a1147cf8451d5c8fe33"
EXCERPT = "a22ee0c6f52e9a7cf83f42cdc399bf73658bb1eb20158e3a6a4d3bc5e1364203"
REFERENCE = (
    pathlib.Path(__file__).resolve().parents[1] / "verification/upstream/451.lean.txt"
)
MARKER = "-- Excerpt of FormalConjectures/ErdosProblems/451.lean. Upper bound from lines 283-286.\n"
IMPORTS = """import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
"""


def make_api() -> str:
    """Retain the elementary declarations through the admissibility criterion."""
    s = REFERENCE.read_text()
    if hashlib.sha256(s.encode()).hexdigest() != EXCERPT:
        raise ValueError("Unexpected Formal Conjectures excerpt")
    copyright, rest = s.split("module\n", 1)
    rest = rest[rest.index("namespace Erdos451") :]
    rest = rest[: rest.index(MARKER)]
    rest = re.sub(r"@\[category API, AMS 11\]\n", "", rest).replace(
        "@[simp, category API, AMS 11]", "@[simp]"
    )
    return (
        copyright
        + """-- Adapted from FormalConjectures/ErdosProblems/451.lean at 645714704043bd505251d91ef40daa5b544821a5.
-- Only the elementary prefix is used. Imports and attributes target Mathlib v4.35.0.
module

"""
        + IMPORTS.replace("import ", "public import ")
        + "\n@[expose] public section\n\n"
        + rest.strip()
        + "\n\nend Erdos451\n"
    )


def compare_source(path: pathlib.Path):
    """Check the excerpt against the complete pinned upstream file."""
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE:
        raise ValueError("Unexpected Formal Conjectures revision")
    lines = raw.splitlines(keepends=True)
    excerpt = (
        b"".join(lines[:204]) + MARKER.encode() + b"".join(lines[282:287] + lines[298:])
    )
    if excerpt != REFERENCE.read_bytes():
        raise ValueError("Formal Conjectures excerpt differs from upstream")
    print("Matched the elementary API and upper bound to the pinned upstream file")
