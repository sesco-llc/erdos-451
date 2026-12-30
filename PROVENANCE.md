# Provenance and credit

## Source integrity

The proofs are based on inputs reviewed on **2026-12-30 at 16:06 UTC**. The [SHA-256 ledger](verification/locks.sha256) covers the distributed proofs, dependency pins, verification scripts, comparison inputs and recorded results. The [membership table](lean/projects.tsv) determines which versions of modules enter each proof.

The 782 Lean files form the import closures of the two #451 proofs and their audits, including the [1979 formulation](lean/base/Erdos451/Original.lean) and its [upper bound](lean/base/AuditOriginal.lean). Audits refer to locally rebuilt proof objects and independent checks of the exported declarations.

## Mathematical sources and adaptations

* **Paul Erdős**, [*Some unconventional problems in number theory*](https://static.renyi.hu/~p_erdos/1979-23.pdf#page=8), *Acta Mathematica Academiae Scientiarum Hungaricae* 33 (1979), 71–80, §3. See also [Thomas Bloom's contemporary formulation of #451](https://www.erdosproblems.com/451).
* **Wouter van Doorn and Quanyu Tang**, [*Consecutive integers free of certain prime factors*](https://arxiv.org/abs/2606.19863v2), Theorem 1.1. Their published lower bound supplies the other inequality in the introduction. The Lean development here proves the upper bound.
* **Google DeepMind, Formal Conjectures authors**, [revision 645714704043bd505251d91ef40daa5b544821a5](https://github.com/google-deepmind/formal-conjectures/tree/645714704043bd505251d91ef40daa5b544821a5). The [reference excerpt](verification/upstream/451.lean.txt) retains the license, elementary definitions and upper-bound challenge. [benchmark.py](scripts/benchmark.py) pins the SHA-256 of the complete upstream file and checks the excerpt. It changes the imports and removes metadata to compile the elementary API against Mathlib. The quantitative comparison statements were written for this work.
* **OpenAI**, [mathematics repository at d8a83e95f2784780115951f4e26343f0de305676](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). Its [catalogue](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/formalization.yaml) credits OpenAI. Its [description of production](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md) describes an internal AI model. The precise dependencies are `jointRadicalBound` and `Effective.one_target` with their import closures. Their use makes no claim about the rest of that project. The [vendor tree](lean/vendor/OAI) contains 683 distinct modules matched byte for byte to upstream. Each project imports a subset.
* The [two modified modules](lean/one-target/OAI/NumberTheory/ABC) expand the cap from `σ.S` to `σ.S * Fintype.card Row` and pay the extra logarithmic cost. The [patch](verification/upstream/one_target.patch) applies to the vendor tree. The first two lines of each edited file are the additional notices. The qualitative proof uses the original files and the quantitative proof uses the edits. Twelve additional files carry explicit OpenAI adaptation notices. The [axis argument](lean/shared/Rates451/Axis.lean), [weighted sampling](lean/shared/Sampling/Main.lean) and related files specialize OpenAI's jet-counting, Witt polynomial, projection and obstruction arguments. Preserve their source-level credits.
* **Lean and Mathlib contributors** supply the kernel, elaborator and mathematical library. See [Lean](https://github.com/leanprover/lean4/tree/5045d0056413266e57c625dcd7c365b10e377c52), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and the [complete Lake dependency lock](lean/lake-manifest.json). `Rates451.WindowMass` adapts the Bertrand argument credited to Patrick Stevens and Bolton Bailey. Its copyright notice is preserved.
* **Checking tools.** [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), [Comparator](https://github.com/leanprover/comparator/tree/d03acab154d269c06e60e4de7e4cc85deebff94b) and [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) are fetched only for the independent checks. The verification driver combines checks for the two Lean projects. The Comparator entry point preserves upstream's notice in the generated file and replaces the command-line interface for checking local exports.

## Acknowledgment

OpenAI Codex was instrumental in constructing our proof of the subexponential upper bound for Erdős problem #451 and formalizing it in Lean.

## License

The original Lean sources, verification tools and documentation in this repository are distributed under the [Apache License, Version 2.0](LICENSE). Third-party material retains its original copyright and license notices.

The Apache 2.0 license texts for [OpenAI](verification/upstream/LICENSE-math), [Google DeepMind Formal Conjectures](verification/upstream/LICENSE-Formal-Conjectures) and [Mathlib](verification/upstream/LICENSE-mathlib) accompany the corresponding sources. The unmodified modules in [lean/vendor/OAI](lean/vendor/OAI) retain upstream references to `LICENSE`, distributed here as [verification/upstream/LICENSE-math](verification/upstream/LICENSE-math).

## Reviewing changes

Review additions individually. Check definitions, theorem binders, small cases, source credits and licensing. Include only proved results needed for #451. Update the project membership when the import graph changes. Rebuild each affected project in a fresh directory, compare public signatures, inspect the axiom reports and replay the external checks before updating the matrix. Include updated reports in the same change. Regenerate the ledger in Git path order from every tracked file under the three directories below, excluding the ledger itself. From the repository root on a system with GNU coreutils run

```sh
git ls-files -z -- lean scripts verification ':!verification/locks.sha256' | xargs -0 sha256sum > verification/locks.sha256
python3 -B scripts/check.py
```
