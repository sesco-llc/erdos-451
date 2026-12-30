module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.InitialPolynomial
public import OAI.NumberTheory.Vojta.Geometry.JetCounting.ExponentialMoment

/-!
# A separate tolerance for each shared-factor test
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Sampling

open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

def ceilOdd (m : ℕ) : ℕ := ⌈oddH m⌉₊

def degreeCap (m p r : ℕ) : ℝ := (r : ℝ) * (ceilOdd m + 33) * (((m+1)^3 * p^m : ℕ) : ℝ)

def WeightedSeed : Prop :=
  ∀ {α β K : Type} [Fintype α] [Fintype β] [Field K] [DecidableEq α]
    {m p : ℕ} [Fact p.Prime] [CharP K p],
    0 < m → 2 ≤ Fintype.card α →
    ∀ (M : β → (Matrix α α (W p (m+1) K))ˣ)
      (i j : β → α) (_ : ∀ b, i b ≠ j b)
      (L : β → ℝ),
      (∀ b, 34 * (Fintype.card α : ℝ) + 2 * ceilOdd m ≤ L b) →
      (∑ b, Real.exp (32 * (Fintype.card α : ℝ) + 4 * ceilOdd m - L b / 4)) < 1/2 →
      ∃ f, f ≠ 0 ∧ Deg (wt p) (degreeCap m p (Fintype.card α)) f ∧
        ∀ b, Low (baseWt (i b))
          (degreeCap m p (Fintype.card α) - 3 * L b * (((m+1)^3 * p^m : ℕ) : ℝ))
          (share p (i b) (fun a => if a = j b then 0 else 1) (pull (M b).val f))

end Erdos451.Rates.Sampling

