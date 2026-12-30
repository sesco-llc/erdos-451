# Provenance and credit

## Source integrity

The original proof inputs were reviewed on 2026-12-30 at 16:06 UTC. The [SHA-256 ledger](verification/locks.sha256) covers the proof sources, dependency pins, verification scripts and comparison inputs. The [Lake configuration](lean/lakefile.toml) places the proofs and their dependencies in one project. The [Challenge](lean/Challenge.lean) imports only Mathlib. The [Solution](lean/Solution.lean) imports the two upper bounds and the [1979 formulation](lean/shared/Erdos451/Original.lean) independently of the Challenge.

## Mathematical sources and adaptations

* **Paul Erdős**, [*Some unconventional problems in number theory*](https://static.renyi.hu/~p_erdos/1979-23.pdf#page=8), *Acta Mathematica Academiae Scientiarum Hungaricae* 33 (1979), 71–80, §3. See also [Thomas Bloom's contemporary formulation of #451](https://www.erdosproblems.com/451).
* **Wouter van Doorn and Quanyu Tang**, [*Consecutive integers free of certain prime factors*](https://arxiv.org/abs/2606.19863v2), Theorem 1.1. Their published lower bound supplies the other inequality in the introduction. The Lean development here proves the upper bound.
* **Google DeepMind, Formal Conjectures authors**, [revision 645714704043bd505251d91ef40daa5b544821a5](https://github.com/google-deepmind/formal-conjectures/tree/645714704043bd505251d91ef40daa5b544821a5). The [reference excerpt](verification/upstream/451.lean.txt) retains the license, elementary definitions and upper-bound challenge. [benchmark.py](scripts/benchmark.py) pins the SHA-256 of the complete upstream file and checks the excerpt. It changes the imports and removes metadata to compile the elementary API against Mathlib. The quantitative and original-formulation comparison statements were written for this work.
* **OpenAI**, [mathematics repository at d8a83e95f2784780115951f4e26343f0de305676](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676). Its [catalogue](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/formalization.yaml) credits OpenAI. Its [description of production](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/README.md) describes an internal AI model. The precise dependencies are `jointRadicalBound` and `Effective.one_target` with their import closures. Their use makes no claim about the rest of that project. The [vendor tree](lean/vendor/OAI) contains the 683 modules needed from that source. The [adaptation patch](verification/upstream/adaptations.patch) records every difference from upstream, including compatibility edits for Mathlib 4.35. Reversing the patch recovers the [original files by SHA-256](verification/upstream/oai.sha256).
* The [alternative bound](lean/vendor/OAI/NumberTheory/ABC/Probes.lean) increases from `σ.S` to `σ.S * Fintype.card Row`. The [cost estimate](lean/vendor/OAI/NumberTheory/ABC/Cost/MarkedResult.lean) accounts for the larger choice. In the [qualitative argument](lean/vendor/OAI/NumberTheory/Vojta/Unbounded/LinearForms/UniformBoundOfObstruction.lean) the original bound suffices because the row type is nonempty. This allows the two arguments to share one library. Twelve local files in the [proof sources](lean/shared) carry explicit OpenAI adaptation notices. The [axis argument](lean/shared/Rates451/Axis.lean), [weighted sampling](lean/shared/Sampling/Main.lean) and related files specialize OpenAI's jet-counting, Witt polynomial, projection and obstruction arguments. Preserve their source-level credits.
* **Lean and Mathlib contributors** supply the kernel, elaborator and mathematical library. See [Lean](https://github.com/leanprover/lean4/tree/eb6cafb7290e8bd5f2937522d8d804f58f02bafc), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and the [complete Lake dependency lock](lean/lake-manifest.json). `Rates451.WindowMass` adapts the Bertrand argument credited to Patrick Stevens and Bolton Bailey. Its copyright notice is preserved.
* **Checking tools.** [lean4export](https://github.com/leanprover/lean4export/tree/5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe), [Comparator](https://github.com/leanprover/comparator/tree/e3dcf3083fc53d44b27a4431fabf7d43181583f5) and [NanoDa](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) are fetched only for the independent checks. The verification driver exports the Challenge and Solution separately. The Comparator entry point preserves upstream's notice in the generated file and replaces the command-line interface for checking local exports.

## Acknowledgment

James Brofos is the author and responsible maintainer of this formalization. OpenAI Codex was instrumental in constructing our proof of the subexponential upper bound for Erdős problem #451 and formalizing it in Lean.

## License

The original Lean sources, verification tools and documentation in this repository are distributed under the [Apache License, Version 2.0](LICENSE). Third-party material retains its original copyright and license notices.

The Apache 2.0 license texts for [OpenAI](verification/upstream/LICENSE-math), [Google DeepMind Formal Conjectures](verification/upstream/LICENSE-Formal-Conjectures) and [Mathlib](verification/upstream/LICENSE-mathlib) accompany the corresponding sources. The unmodified modules in [lean/vendor/OAI](lean/vendor/OAI) retain upstream references to `LICENSE`, distributed here as [verification/upstream/LICENSE-math](verification/upstream/LICENSE-math).

## Reviewing changes

Review additions individually. Check the mathematical statements, public declarations, source credits and imports. Keep the Challenge independent of the proof. Rebuild in a fresh checkout and repeat the axiom checks and kernel comparisons before recording new results.

Keep the vendored files traceable to the cited revision. Include any upstream edits in the adaptation patch, with prominent notices in modified files. Confirm that reversing the patch recovers the expected bytes. Regenerate the ledger from the tracked paths after staging changes.

```sh
git ls-files -z -- lean scripts verification ':!verification/locks.sha256' | xargs -0 sha256sum > verification/locks.sha256
python3 -B scripts/check.py
```
