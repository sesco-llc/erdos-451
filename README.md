# Prime avoidance in consecutive integers

This branch prepares the formalization for the Palomar Registry. The [verification guide](VERIFICATION.md) records which checks have been completed on this version.

[Erdős problem #451](https://www.erdosproblems.com/451) asks for estimates of $`n_k`$, the least integer $`n \gt 2k`$ for which no prime $`k \lt p \lt 2k`$ divides $`\prod_{i=1}^{k}(n-i)`$.

We establish a subexponential upper bound for $`n_k`$ and give an explicit quantitative refinement. Together with the [lower bound of Wouter van Doorn and Quanyu Tang](https://doi.org/10.1016/j.jnt.2026.10.006), this places $`n_k`$ strictly between polynomial and exponential growth. For every fixed $`d \gt 0`$ and $`\varepsilon \gt 0`$, all sufficiently large integers $`k`$ satisfy

```math
k^d \lt n_k \lt e^{\varepsilon k}.
```

These inequalities establish both growth bounds in Erdős’s 1979 discussion. The precise order of growth of $`n_k`$ remains unknown.

**For non-experts.** Take five consecutive integers. Can they all avoid multiples of every prime between five and ten? Yes. The only such prime is seven, and the block 8 through 12 works. The question is how far one must search when five is replaced by a large number $`k`$. The two bounds show that the position of the first suitable block grows faster than every fixed power of the block length, yet more slowly than any exponential with a fixed base greater than one.

## The upper bound

The [Lean 4 theorem](lean/shared/Erdos451.lean) `Erdos451.erdos_451.upper_bound` proves the [upper-bound statement in Google DeepMind’s Formal Conjectures project](https://github.com/google-deepmind/formal-conjectures/blob/645714704043bd505251d91ef40daa5b544821a5/FormalConjectures/ErdosProblems/451.lean#L283-L286). For every real $`\varepsilon \gt 0`$ there is a threshold $`K`$ such that $`n_k \lt e^{\varepsilon k}`$ whenever $`k\ge K`$. The proof also gives the equivalent limit $`\log n_k=o(k)`$ and a witness with the product written out.

The [definitions and existence proof](lean/shared/Erdos451/Problem.lean) use the strict prime interval $`(k,2k)`$. A sufficiently large multiple of the product of those primes always satisfies the avoidance condition. The definitions also cover $`k=0`$, when both products are empty and $`n_0=1`$.

Write $`L_1(k)=\log k`$ and $`L_{j+1}(k)=\log L_j(k)`$, with natural logarithms. Our [quantitative proof](lean/shared/Rates451/Main.lean) gives the explicit estimate

```math
\log n_k\le 9\cdot10^8 \frac{k}{L_3(k)}
\qquad(k\ge3,\ L_3(k)\ge4\cdot10^9).
```

As $`k`$ tends to infinity, $`1/L_3(k)`$ tends to zero. The estimate gives both $`\log n_k/k=O(1/L_3(k))`$ and $`\log n_k=O(k/L_3(k))`$. The threshold on the third logarithm makes the estimate useful only for extremely large $`k`$. The [verification matrix](VERIFICATION.md) gives the exact Lean statements and the checks for each one.

## What Erdős asked

In [*Some unconventional problems in number theory* (1979), §3, p. 78](https://static.renyi.hu/~p_erdos/1979-23.pdf#page=8), Erdős begins his question with “Estimate, as well as you can”. In our notation, he asks for the size of the least integer $`m_k\ge k`$ for which the product of $`m_k+1,\ldots,m_k+k`$ has no prime factor strictly between $`k`$ and $`2k`$. In the modern formulation $`n_k`$ is the integer immediately after the block. The [change of variables](lean/shared/Erdos451/Original.lean) shows that a starting point $`m`$ satisfies the original condition exactly when $`m+k+1`$ is admissible. Hence $`n_k=m_k+k+1`$ for every $`k`$, including $`m_0=0`$. The formalization proves the subexponential bound for $`m_k`$ as well.

For large $`k`$, taking $`n`$ equal to the product of the primes in the window gives $`n_k\le e^{(1+o(1))k}`$ by the prime number theorem. For small values of $`k`$ this choice can fail the condition $`n \gt 2k`$. For example, the product is 3 when $`k=2`$. [Wouter van Doorn and Quanyu Tang, Theorem 1.1](https://arxiv.org/pdf/2606.19863v2#page=1) prove the complementary lower bound

```math
\log n_k \gt \frac{(\log k)^2}{20\log\log k}
```

for sufficiently large $`k`$. Dividing the right side by $`\log k`$ gives $`\log k/(20\log\log k)`$, which tends to infinity. Hence $`n_k \gt k^d`$ eventually for every fixed $`d \gt 0`$. Subtracting $`k+1`$ preserves superpolynomial growth, so both inequalities also hold for Erdős’s original $`m_k`$.

See van Doorn and Tang, [*Consecutive integers free of certain prime factors*](https://doi.org/10.1016/j.jnt.2026.10.006), *Journal of Number Theory* 294 (2027), 248–255. The Lean proofs here cover the upper bound.

## How the proof works and where the inputs come from

For a prime $`p`$ in the window the forbidden residues of $`n`$ are exactly $`1,\ldots,k`$. Thus $`p-k`$ residues are allowed, including zero. Multiples of the full product solve every local test but can be very large. The proof searches a shorter interval. The main difficulty is to control the interaction of tests at many different primes.

* **Qualitative argument.** The arithmetic input is OpenAI's [joint radical theorem](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L27-L28). It counts a prime once across several rational coordinates. The [rational specialization](lean/shared/Erdos451/Rational.lean) and [change of marked points](lean/shared/Erdos451/Marks.lean) lead to a [bound on clusters](lean/shared/Erdos451/Cluster.lean) of small integers restricted to short lists of residues. The [Fourier argument](lean/shared/Erdos451/Fourier.lean) combines this cluster bound with [geometric sum estimates](lean/shared/Erdos451/FourierPhase.lean) to control the contribution of nonzero frequencies. The zero frequency then supplies a positive main term. The [application](lean/shared/Erdos451/Application.lean) handles primes close to $`k`$ separately.
* **Quantitative argument.** The explicit estimate uses OpenAI's [effective one-target construction](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ABC/Effective/OneTarget.lean). For this application we [enlarge the allowed number of alternatives and adjust the counting inequality](verification/upstream/adaptations.patch). Both changes are proved in the supplied Lean source. The application [weights each direction by its logarithmic size](lean/shared/Rates451/Profiles.lean). The [last step](lean/shared/Rates451/Reciprocal.lean) chooses a parameter proportional to $`L_3(k)`$ to obtain the explicit rate.
* **Definitions and implementation.** Google DeepMind's [Formal Conjectures project](https://github.com/google-deepmind/formal-conjectures/blob/645714704043bd505251d91ef40daa5b544821a5/FormalConjectures/ErdosProblems/451.lean#L283-L286) supplies the elementary API and the benchmark statement. The [Mathlib community](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) supplies the underlying library. [WindowMass](lean/shared/Rates451/WindowMass.lean) adapts an estimate from [Patrick Stevens and Bolton Bailey's Bertrand module](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/Bertrand.lean).

The [provenance guide](PROVENANCE.md) records source revisions, adaptations, AI assistance and third-party licenses. Our work is distributed under the [Apache License 2.0](LICENSE).

## Inspect and reproduce the proof

Start with [Challenge.lean](lean/Challenge.lean). It defines the minimum and states the eleven results selected for comparison, beginning with existence. Only the comparison statements use placeholders. [Solution.lean](lean/Solution.lean) imports the proofs independently.

With Python 3.11 or newer, Git and Elan on `PATH`, run the following commands from the repository root.

```sh
python3 -B scripts/check.py
elan toolchain install "$(cat lean/lean-toolchain)"
python3 -B scripts/cache.py
(cd lean && lake build Challenge Solution)
python3 -B scripts/audit.py build/reports
```

See the [verification guide](VERIFICATION.md) for the comparison procedure, axiom audit and source checks. The [project metadata](lean/formalization.yaml) records the role of OpenAI Codex in constructing the proof and formalizing it in Lean.
