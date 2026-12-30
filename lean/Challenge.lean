/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adapted from FormalConjectures/ErdosProblems/451.lean at 645714704043bd505251d91ef40daa5b544821a5.
-- Only the elementary prefix is used. Imports and attributes target Mathlib v4.35.0.
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Prime avoidance in a block of consecutive integers

The definitions below are adapted from the elementary part of Google DeepMind's
Formal Conjectures statement of Erdős problem 451. The first target ensures
that the minimum exists for every natural number, including zero.

The next two targets give the benchmark upper bound and the avoidance
condition directly. The quantitative estimates use natural logarithms.
The final three statements use the integer before the block, as in Erdős (1979).
All comparison targets are proved in the independent Solution module.
-/

@[expose] public section

namespace Erdos451

/-- Exactly the primes in the strict interval `(k, 2*k)`. -/
def primeWindow (k : ℕ) : Finset ℕ :=
  (Finset.Ioo k (2 * k)).filter Nat.Prime

/-- The product $\prod_{1\le i\le k}(n-i)$. -/
def block (k n : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 k, (n - i)

/-- $n>2k$, and no prime in $(k,2k)$ divides the product of $n-1,\ldots,n-k$. -/
def Admissible (k n : ℕ) : Prop :=
  2 * k < n ∧ ∀ p ∈ primeWindow k, ¬ p ∣ block k n

instance (k n : ℕ) : Decidable (Admissible k n) :=
  inferInstanceAs (Decidable (2 * k < n ∧ ∀ p ∈ primeWindow k, ¬ p ∣ block k n))

/-- Existence of an admissible endpoint for every block length. -/
theorem exists_admissible (k : ℕ) : ∃ n, Admissible k n := by sorry

/-- The least admissible integer $n_k$, extended to $k=0$. -/
def least (k : ℕ) : ℕ := Nat.find (exists_admissible k)

/-- Every positive exponential rate eventually bounds the least admissible n. -/
theorem erdos_451.upper_bound :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (least k : ℝ) < Real.exp (ε * (k : ℝ)) := by sorry

/-- Avoidance stated directly, with no use of the name of the minimum. -/
theorem erdos_451.existence :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ n : ℕ, 2 * k < n ∧ (n : ℝ) < Real.exp (ε * (k : ℝ)) ∧
        ∀ p : ℕ, p.Prime → k < p → p < 2 * k →
          ¬ p ∣ ∏ i ∈ Finset.Icc 1 k, (n - i) := by sorry

/-- The same conclusion in little-o notation. -/
theorem erdos_451.log_least :
    (fun k : ℕ => Real.log (least k : ℝ)) =o[Filter.atTop] (fun k : ℕ => (k : ℝ)) := by sorry

open Real Filter Asymptotics

/-- An explicit upper bound once the third iterated logarithm is sufficiently large. -/
theorem erdos_451.explicit {k : ℕ} (hk : 3 ≤ k) (hx : 4 * 10^9 ≤ log (log (log (k:ℝ)))) :
    log (least k) ≤ 9*10^8*k/log (log (log (k:ℝ))) := by sorry

theorem erdos_451.relative_rate :
    (fun k : ℕ => log (least k) / k) =O[atTop]
      (fun k : ℕ => 1 / log (log (log (k:ℝ)))) := by sorry

theorem erdos_451.rate_zero :
    Tendsto (fun k : ℕ => 1 / log (log (log (k:ℝ)))) atTop (nhds 0) := by sorry

theorem erdos_451.quantitative :
    (fun k : ℕ => log (least k)) =O[atTop]
      (fun k : ℕ => (k:ℝ) / log (log (log (k:ℝ)))) := by sorry

/-- The original condition on the integer preceding the block. -/
def Original (k m : ℕ) : Prop :=
  k ≤ m ∧ ∀ p ∈ primeWindow k, ¬ p ∣ ∏ i ∈ Finset.Icc 1 k, (m + i)

theorem original_iff (k m : ℕ) :
    Original k m ↔ Admissible k (m + k + 1) := by sorry

theorem original_minimum (k : ℕ) :
    IsLeast {m | Original k m} (least k - (k+1)) ∧
    least k - (k+1) + k + 1 = least k := by sorry

theorem original_upper_bound :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ m : ℕ, IsLeast {u | Original k u} m ∧ (m : ℝ) < Real.exp (ε * (k : ℝ)) := by sorry

end Erdos451
