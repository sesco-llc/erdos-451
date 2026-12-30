/-
Adapted from openai/math d8a83e95f2784780115951f4e26343f0de305676.
Copyright OpenAI. Distributed under the Apache 2.0 license in verification/upstream/LICENSE-math.
This specialization tests the directions of small residue vectors.
-/
module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SharedFactors

/-!
# The pattern of a single primitive direction

Restrict the order test of openai/math, JetCount.SharedFactors, to
the case of a common divisor in all but one of the coordinates.
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Axis
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial

section
variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]

def Pattern (E : ℕ) (r : α → ℕ) : Prop :=
  (∀ i, r i ≤ E) ∧ (∀ i, r i ≤ 1) ∧ (∑ i, r i) + 1 = Fintype.card α

structure Target [DecidableEq α] [NeZero s] (E : ℕ)
    (M : β → (Matrix α α (W p s R))ˣ) (loss : β → ℝ) (ρ D : ℝ)
    (f : WP α s R) : Prop where
  deg : Deg (wt p) D f
  order (b : β) (r : α → ℕ) (hr : Pattern E r)
    {σ : Type} {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (G : W p s (MvPolynomial σ R))
    (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G))
    (hΔ : ∀ j, WLow w (E + s) (Δ j)) :
    let t : ℝ := ↑(∑ j, r j)
    Low w (((t - 1) / Fintype.card α - t / E - loss b / (Fintype.card α:ℝ)^2 + (E + s) * ρ) * D)
      (waeval (fun j => G ^ r j * Y j + Δ j) (pull (M b).val f))

end

open Filter

/-- Avoiding `P` suffices for targeting nonvanishing,
at all scales divisible by the prescribed `T₀`. -/
def Avoid {s p : ℕ} [NeZero s] [Fact p.Prime] {α β : Type}
    [Fintype α] [DecidableEq α] (E T₀ : ℕ)
    (M : β → (Matrix α α (W p s (ZMod p)))ˣ) (loss : β → ℝ) (ρ : ℝ)
    (P : MvPolynomial α (ZMod p)) : Prop :=
  ∀ x : α → W p s (ZMod p), eval (W.base ∘ x) P ≠ 0 →
    ∀ T : ℕ, T₀ ∣ T →
      ∃ f, Target E M loss ρ (T * (p : ℝ) ^ (s - 1)) f ∧ waeval x f ≠ 0



end Erdos451.Rates.Axis
