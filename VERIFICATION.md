# Verification of the upper bound for Erdős problem 451

## Results

Here `P` abbreviates `Erdos451.erdos_451` and $`L_3(k)=\log\log\log k`$. The pinned [Formal Conjectures challenge](verification/upstream/451.lean.txt#L205-L209) concerns the first row. The explicit estimate has a separate [local comparison specification](verification/specs/refined/Challenge.lean.txt). The published lower bound is outside the Lean verification.

| Statement | Lean declaration | Project | Lean | Axioms | Comparator | Nanoda |
|---|---|---|---|---|---|---|
| $`n_k \lt e^{\varepsilon k}`$ eventually for each $`\varepsilon \gt 0`$ | [`P.upper_bound`](lean/base/Erdos451.lean) | base | Pass | Standard | Pass (DeepMind) | Pass |
| Product witness with the same bound | [`P.existence`](lean/base/Erdos451.lean) | base | Pass | Standard | — | Pass |
| $`\log n_k=o(k)`$ | [`P.log_least`](lean/base/Erdos451.lean) | base | Pass | Standard | — | Pass |
| Original condition and $`n_k=m_k+k+1`$ | [`Erdos451.original_iff`, `Erdos451.original_minimum`](lean/base/Erdos451/Original.lean) | base | Pass | Standard | — | Pass |
| Same upper bound for the original minimum $`m_k`$ | [`Erdos451.original_upper_bound`](lean/base/AuditOriginal.lean) | base | Pass | Standard | — | Pass |
| $`\log n_k\le 9\cdot10^8 k/L_3(k)`$ for $`k\ge3`$, $`L_3(k)\ge4\cdot10^9`$ | [`P.explicit`](lean/refined/Rates451/Main.lean) | refined | Pass | Standard | Pass (local) | Pass |
| $`\log n_k/k=O(1/L_3(k))`$ and $`1/L_3(k)\to0`$ | [`P.relative_rate`, `P.rate_zero`](lean/refined/Rates451/Main.lean) | refined | Pass | Standard | Pass (local) | Pass |
| $`\log n_k=O(k/L_3(k))`$ | [`P.quantitative`](lean/refined/Rates451/Main.lean) | refined | Pass | Standard | Pass (local) | Pass |

**Standard** means that Lean reports only `propext`, `Classical.choice` and `Quot.sound`. A dash means that no separate comparison statement was used. Read the [qualitative signatures](verification/reports/base.txt) and [quantitative signatures](verification/reports/refined.txt) for the exact definitions, types and dependencies, including OpenAI's `jointRadicalBound` and the adapted `one_target`. The audit tables cover [14 qualitative](verification/reports/base.tsv) and [15 quantitative](verification/reports/refined.tsv) checks. The [replay record](verification/reports/replay.json) gives declaration counts, comparison outcomes and export checksums for the [three cases](verification/cases.json). The cases share many dependencies, so the declaration counts overlap.

## Reproduction

Use Python 3.11 or later, Git, patch and Elan with its binaries on `PATH`. The pinned release is Lean 4.34.1 (commit `5045d0056413266e57c625dcd7c365b10e377c52`). The [Lake manifest](lean/lake-manifest.json) fixes Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and pins its transitive dependencies. From a clean checkout run

```sh
python3 -B scripts/check.py
elan toolchain install "$(cat lean/lean-toolchain)"
python3 -B scripts/cache.py
python3 -B scripts/build.py build/proofs --jobs 3
python3 -B scripts/audit.py build/proofs build/reports
diff -u verification/reports/base.txt build/reports/base.txt
diff -u verification/reports/refined.txt build/reports/refined.txt
```

Use a new proof directory each time. To reproduce a single project, append `--projects base` or `--projects refined` to the cache, build and audit commands and compare the corresponding report. The [membership table](lean/projects.tsv) maps each source path to its project or projects. Dropping the first two path components and replacing slashes with dots gives the Lean module name.

* The [offline check](scripts/check.py) validates SHA-256 hashes, the effective-input patch, benchmark extraction, proof-gap checks and local links. Every tracked Lean source must belong to the import closure of a #451 proof or its audit. The optional `--benchmark FILE` checks the excerpt against the complete [pinned source](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/645714704043bd505251d91ef40daa5b544821a5/FormalConjectures/ErdosProblems/451.lean). Use `--archive FILE` to compare all vendored modules and their license with the [OpenAI source archive](https://codeload.github.com/openai/math/tar.gz/d8a83e95f2784780115951f4e26343f0de305676), approximately 1 GB.
* The [builder](scripts/build.py) checks the Lean version and the Git revisions and tracked files of the Lake packages. It compiles with warnings as errors and one thread per Lean process. The qualitative and quantitative proofs have separate object directories because two imported modules have different versions. Their 669 and 631 modules require 794 compilation units in a combined build. A shared unit must have identical source paths and identical transitive inputs within that run.
* The [audit](scripts/audit.py) checks every `#print axioms` report in the audit modules, including names and multiplicities. It imports the compiled targets in a fresh Lean process and prints their types and axioms. The static scan looks for proof holes and unsafe primitives. Two reviewed upstream modules contain tactic elaborators, [Bound](lean/vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Bound.lean) and [GenericPoint](lean/vendor/OAI/NumberTheory/Transcendence/Shared/GenericPoint.lean).

The [module dependency check](verification/Dependencies.lean.txt) traverses the types and proof terms of the public theorems in Lean’s checked environment. It confirms that the two cited OpenAI inputs occur in the proofs. In a combined run, each of the 97 local proof modules must contribute a declaration to at least one target. This includes the two patched modules. The two files containing only audit commands are exempt. Unmodified upstream files are preserved intact with their required imports, so those modules can contain unused declarations. The comparison specifications and audit queries never enter the proof imports.

## Independent checks

Install Bash and Rust with Cargo. From the same checkout run

```sh
bash scripts/checkers.sh build/tools
python3 -B scripts/external.py build/tools build/proofs build/external
```

Use fresh tool and export directories. For the qualitative proof alone append `--cases base original` to the second command. For the quantitative proof use `--cases refined`. The [tool builder](scripts/checkers.sh) checks out pinned revisions and uses Cargo's lockfile. It builds lean4export and Comparator with Lean 4.34.1, including a [local entry point](verification/Entry.lean.txt) to run Comparator on two exported files.

The intentional `sorry` placeholders occur in the reference data. The challenge compiles separately, outside the solution search path. Only the elementary API of the reference is used in the proofs. Comparator checks the statements, dependencies and permitted axioms, then replays the solution with Lean's kernel. Nanoda independently checks the solution exports and rejects unapproved axioms. These checks cover the selected declarations and their transitive dependencies. They do not replay all of Mathlib. Run this procedure on trusted source code as it provides no sandbox.

## Resources and continuous integration

For planning, allow 20 GiB of free disk space for compilation or 35 GiB if running the independent checks. A build on two cores may take 1–3 hours per project, plus time for the independent checks. Start with `--jobs 1` if memory is limited.

[Source integrity](.github/workflows/sources.yml) runs on pushes and pull requests with a five-minute cap. [Lean verification](.github/workflows/lean.yml) is manual, one project per invocation, with optional independent checks and a 340-minute cap. The workflow requests a partial Mathlib cache and one build worker. Large exports may need more resources than a [standard private Linux runner](https://docs.github.com/en/actions/reference/runners/github-hosted-runners#standard-runners-for-private-repositories) provides. No paid runners or scheduled builds are configured.
