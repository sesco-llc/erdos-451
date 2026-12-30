/-
Adapted from openai/math d8a83e95f2784780115951f4e26343f0de305676.
Copyright OpenAI. Distributed under the Apache 2.0 license in verification/upstream/LICENSE-math.
This specialization tests the directions of small residue vectors.
-/
module

public import Rates451.Axis
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Extraction
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.FrameSubstitution
import OAI.NumberTheory.ABC.Vanishing.Bounds
import OAI.NumberTheory.ABC.Witt.Bounds
import OAI.NumberTheory.ABC.Witt.WeightsCoeffL

noncomputable section
namespace Erdos451.Rates.Axis
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Vanishing

variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]
variable {f : WP α s R}

/- Specialization of openai/math JetCount.Extraction to the single pattern. -/
variable [DecidableEq α] [NeZero s]
  {E : ℕ} {M : β → (Matrix α α (W p s R))ˣ} {loss : β → ℝ} {ρ D : ℝ}

lemma extract_axis (hf : Target E M loss (2 * ρ) D f)
    (u : W p s (WP α s R))
    {m : α × Fin s →₀ ℕ} (hm : Finsupp.weight (wt p) m ≤ ρ * D) :
    Target E M loss ρ D (extract u wx m f) := by
  refine ⟨deg_extract hf.deg u wx m, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ t
  -- move into frame b
  let η : α → W p s (WP α s R) :=
    ((M b)⁻¹.val.map (W.map C)).mulVec wx
  have hη : ((M b).val.map (W.map C)).mulVec η = wx := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  let v : α × Fin s → ℝ := (E + (s : ℝ)) • wt p
  have ηlow (i) : WLow v (E + s) (η i) := by
    rw [← zero_add (E + (s : ℝ))]
    refine WLow.sum fun j _ => WLow.map_C.mul ?_
    exact fun _ => Low.X le_rfl
  -- order estimate before taking the coefficient
  have nn : ∀ i, 0 ≤ Sum.elim v w i := by
    rintro (i | i)
    · exact mul_nonneg (by positivity : 0 ≤ E + (s : ℝ)) (wt_nonneg p i)
    · exact hw i
  let L := W.map (p := p) (s := s) (rename (R := R) (Sum.inl (α := α × Fin s) (β := σ)))
  let N := W.map (p := p) (s := s) (rename (R := R) (Sum.inr (α := α × Fin s) (β := σ)))
  have hNG : Low (Sum.elim v w) 1 (W.base (N G)) :=
    hG.rename fun _ => le_rfl
  have hpert (i) :
      WLow (Sum.elim v w) (E + s) (L u * N (Δ i) + L (η i)) := by
    refine WLow.add ?_ (fun j => (ηlow i j).rename fun _ => le_rfl)
    rw [← zero_add (E + (s : ℝ))]
    exact (WLow.any nn).mul (fun j => (hΔ i j).rename fun _ => le_rfl)
  have hstep := hf.order b r hr nn (N G) (fun i => L u * N (Y i)) _ hNG hpert
  -- take coefficient with cost (E+s) * wt(m)
  rw [pull_extract _ u hη, waeval_extract_poly,
    show (fun i => L u * N (G ^ r i * Y i + Δ i) + L (η i)) =
      (fun i => N G ^ r i * (L u * N (Y i)) + (L u * N (Δ i) + L (η i))) by
        funext i; rw [map_add, map_mul, map_pow, mul_add, add_assoc, mul_left_comm]]
  refine (hstep.coeffL m).mono ?_
  rw [weight_smul]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ E + (s : ℝ))]

/-- If the index is small after scaling, extract a suitable polynomial
nonzero at the target. -/
public lemma Target.extract (hf : Target E M loss (2 * ρ) D f)
    {x : α → W p s R} (u : W p s R)
    (hx : ¬ Low (wt p) (ρ * D) (shift (fun i => u * x i) f)) :
    ∃ g, Target E M loss ρ D g ∧ waeval x g ≠ 0 := by
  unfold Low OnSupp at hx
  push Not at hx
  obtain ⟨m, hm, hwt⟩ := hx
  refine ⟨_, extract_axis hf (W.map C u) hwt.le, ?_⟩
  simpa only [waeval_extract, shift, map_mul] using mem_support_iff.mp hm

/-- Multiplying the scale. -/
public lemma Target.pow (hf : Target E M loss ρ D f) (k : ℕ) :
    Target E M loss ρ (k * D) (f ^ k) := by
  refine ⟨hf.deg.pow _, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ t
  rw [map_pow, map_pow, mul_left_comm]
  exact (hf.order b r hr hw G Y Δ hG hΔ).pow _

end Erdos451.Rates.Axis
