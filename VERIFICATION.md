# Verification of the upper bounds for Erdős problem 451

This branch ports the proofs to a single Lake project on Lean 4.35.0. Both the [Challenge](lean/Challenge.lean) and the [Solution](lean/Solution.lean) compiled. The [axiom audit](verification/reports/axioms.tsv) found only `propext`, `Classical.choice` and `Quot.sound` in all 31 queries. The [signature report](verification/reports/signatures.txt) gives the definitions, comparison targets and two upstream inputs. A separate traversal of the proof terms confirmed dependencies on both arithmetic inputs and all 95 local proof modules.

Comparator matched all eleven targets and the Lean kernel accepted the solution. The [replay report](verification/reports/replay.json) records the two export hashes and independent checks. Both con-ron in verified mode and NanoDa accepted the same solution export. The [local registry checks](#palomar-project-layout) passed for all 782 source files and the eleven targets. Palomar evaluates each submission independently.

## Comparison targets

The [Comparator configuration](lean/comparator.json) lists the eleven targets. Here `P` denotes `Erdos451.erdos_451` and `L₃` denotes the third iterated natural logarithm. Read each statement in the Challenge alongside the indicated proof.

| Result | Lean declaration | Proof |
|---|---|---|
| Existence for every block length | `Erdos451.exists_admissible` | [Existence](lean/shared/Erdos451/Problem.lean) |
| Every positive exponential rate eventually bounds the minimum | `P.upper_bound` | [Upper bound](lean/shared/Erdos451.lean) |
| Product witness with strict prime and endpoint inequalities | `P.existence` | [Witness](lean/shared/Erdos451.lean) |
| Little-o limit for the logarithm | `P.log_least` | [Limit](lean/shared/Erdos451.lean) |
| Explicit bound with coefficient 9 · 10⁸ for k ≥ 3 and L₃(k) ≥ 4 · 10⁹ | `P.explicit` | [Explicit bound](lean/shared/Rates451/Main.lean) |
| Relative rate and convergence of 1/L₃(k) to zero | `P.relative_rate`, `P.rate_zero` | [Decay](lean/shared/Rates451/Main.lean) |
| Logarithmic upper bound of order O(k/L₃(k)) | `P.quantitative` | [Quantitative bound](lean/shared/Rates451/Main.lean) |
| Original condition and exact relation between the minima | `Erdos451.original_iff`, `Erdos451.original_minimum` | [Original minimum](lean/shared/Erdos451/Original.lean) |
| Upper bound for the original minimum | `Erdos451.original_upper_bound` | [Original upper bound](lean/shared/AuditOriginal.lean) |

## Local checks

Use Git, Python 3.11 or newer and Elan. Start from a clean checkout of the `palomar` branch with the repository root as the current directory. Use fresh output directories on subsequent runs.

```sh
python3 -B scripts/check.py
elan toolchain install "$(cat lean/lean-toolchain)"
python3 -B scripts/cache.py
(cd lean && lake build Challenge Solution)
python3 -B scripts/audit.py build/reports
diff -u verification/reports/axioms.tsv build/reports/axioms.tsv
diff -u verification/reports/signatures.txt build/reports/signatures.txt
```

Lean issues warnings for the eleven intentional `sorry` declarations in the Challenge. Some upstream modules also produce deprecation or style warnings with Mathlib 4.35.

The [offline checks](scripts/check.py) cover the SHA-256 ledger, module headers and sizes, import graph, benchmark definitions and upper bound, comparison targets, license, local links and proof-gap tokens. The two reviewed upstream tactic elaborators are in [Bound](lean/vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Bound.lean) and [GenericPoint](lean/vendor/OAI/NumberTheory/Transcendence/Shared/GenericPoint.lean).

For additional upstream checks, supply the [pinned benchmark](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/645714704043bd505251d91ef40daa5b544821a5/FormalConjectures/ErdosProblems/451.lean) with `--benchmark FILE` or the [OpenAI archive](https://codeload.github.com/openai/math/tar.gz/d8a83e95f2784780115951f4e26343f0de305676) with `--archive FILE`. The archive check reverses the adaptation patch on a temporary copy and compares all 683 modules and the license against the original distribution.

The [compiler pin](lean/lean-toolchain) and [Lake manifest](lean/lake-manifest.json) identify the dependencies. The [audit](scripts/audit.py) imports the compiled solution in a fresh process. It reports signatures and checks the public results and intermediate lemmas for axioms beyond `propext`, `Classical.choice` and `Quot.sound`. A [separate dependency query](verification/Dependencies.lean.txt) traverses proof terms to confirm the OpenAI inputs and coverage of the local modules.

## Kernel comparison

Install Bash and Rust with Cargo. From the same checkout run the following commands.

```sh
bash scripts/checkers.sh build/tools
python3 -B scripts/external.py build/tools build/external
```

The [tool builder](scripts/checkers.sh) pins lean4export, Comparator and NanoDa. The [local entry point](verification/Entry.lean.txt) calls Comparator on separate exports. The [replay driver](scripts/external.py) checks the target declarations, their allowed axioms and Lean kernel replay, then replays the same solution export using the Lean toolchain’s con-ron in verified mode and NanoDa. The [registry checker pins](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/checker-revisions.json) use con-ron from Lean 4.37.0-rc2 for this toolchain. The local run uses the one supplied with Lean 4.35.0. Use trusted source code for local runs. These commands provide no sandbox.

The two totals count inductive declarations differently. The export has 104,584 declaration records, including 1,670 inductive blocks. Counting their 1,823 constructors and 1,672 recursors separately gives 108,079 declarations. These are the totals reported by con-ron and NanoDa respectively.

A further check with the NanoDa binary bundled with Lean 4.35.0 accepted all 108,079 declarations in the same export. To repeat that check after the steps above, run

```sh
nano=$(cd lean && lean --print-prefix)/bin/nanoda_bin
(cd build/external && "$nano" nanoda.json)
```

## Palomar project layout

The selected project is `lean`. The repository-relative paths are [lean/comparator.json](lean/comparator.json) and [lean/formalization.yaml](lean/formalization.yaml). The [license](LICENSE) belongs at the repository root. The [registry procedure](https://palomar-registry.org/how-to-submit) verifies a specific commit and includes independent mechanical and editorial checks. The local reports do not constitute a registry decision.

To reproduce the local registry checks after fetching the Lean dependencies, use Python 3.11 for the registry's pinned PyYAML wheels. Run these commands from the repository root. The validator reads the source files and metadata locally and makes no submission.

```sh
git clone --no-checkout https://github.com/PalomarRegistry/PalomarSubmission.git build/policy
git -C build/policy checkout --detach e6254aed82dfc3bace3b4a7109c2c29a1cca56e8
python3.11 -m venv build/preflight
build/preflight/bin/python -m pip install --require-hashes -r build/policy/requirements.txt
build/preflight/bin/python -B scripts/preflight.py build/policy
```

The [local preflight](scripts/preflight.py) checks the selected project, source headers and sizes, metadata and taxonomy, license location, supported Lean version, Mathlib alignment, Comparator configuration and Lake resolution of both entry points. The hosted registry may enforce newer requirements. Lean 4.35.0 is accepted by the pinned verifier. It falls outside the [guaranteed rendering window](https://github.com/PalomarRegistry/PalomarSubmission/blob/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8/verso-toolchains.json), so the hosted rendering of the Challenge remains to be checked.

## Resources

Allow tens of GiB of free disk space and several hours for a first build with independent checks. The [source integrity workflow](.github/workflows/sources.yml) checks the tracked files on pushes and pull requests. The [manual workflow](.github/workflows/lean.yml) can compile both modules and run the local checks, with a 340-minute limit. A hosted runner may run out of memory or disk space on large exports.
