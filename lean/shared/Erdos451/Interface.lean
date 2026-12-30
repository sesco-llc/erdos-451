module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

/-!
# The intermediate estimates for short prime avoidance

The number of coordinates and the finite set of rational marks are both
fixed before applying the height inequality. Each prime contributes once
to the entire tuple.
-/

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace Erdos451

def qHeight (q : ℚ) : ℝ :=
  Real.log ((max q.num.natAbs q.den : ℕ) : ℝ)

def markFactors (a q : ℚ) : Finset ℕ :=
  (q.num * (a.den : ℤ) - a.num * (q.den : ℤ)).natAbs.primeFactors

def markedPrimes {ι : Type} [Fintype ι] (A : Finset ℚ) (z : ι → ℚ) : Finset ℕ :=
  Finset.univ.biUnion fun i =>
    (z i).den.primeFactors ∪ A.biUnion fun a => markFactors a (z i)

def logMass (s : Finset ℕ) : ℝ :=
  ∑ p ∈ s, Real.log (p : ℝ)

def MarkIneq (A : Finset ℚ) (t : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (δ : ℝ), 0 < δ →
    ∃ (F : MvPolynomial ι ℚ) (C : ℝ), F ≠ 0 ∧
      ∀ z : ι → ℚ, eval z F ≠ 0 → (∀ i, z i ∉ A) →
        (t - δ) * (∑ i, qHeight (z i)) ≤ logMass (markedPrimes A z) + C

def JointBound : Prop := MarkIneq {0, 1} 1

def MarkedBound : Prop :=
  ∀ A : Finset ℚ, 2 ≤ A.card → MarkIneq A ((A.card : ℝ) - 1)

def ClusterBound : Prop :=
  ∀ (B : ℕ) (η : ℝ), 0 < η → η < 1 →
    ∃ C : ℕ, ∀ (s : Finset ℕ) (c : ℕ → ℕ) (S : Finset ℤ),
      (∀ p ∈ s, Nat.Prime p) →
      (∀ p ∈ s, ¬ p ∣ c p) →
      (∀ z ∈ S, |(z : ℝ)| ≤ ((∏ p ∈ s, p : ℕ) : ℝ) ^ (1 - η)) →
      (∀ z ∈ S, ∀ p ∈ s, ∃ h : ℤ, h.natAbs ≤ B ∧ z ≡ (c p : ℤ) * h [ZMOD (p : ℤ)]) →
      S.card ≤ C

end Erdos451
