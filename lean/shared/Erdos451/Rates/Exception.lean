module

public import Erdos451.Rates.Frame
public import Erdos451.Rates.Seed
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.ExceptionalPolynomial
import Mathlib.Tactic.Linarith

/-!
# One rational exceptional equation for a prescribed list of directions
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates

open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective
open Filter MvPolynomial
open JetCount
open Fintype (card)
open Real

open scoped Matrix
open NumberField

variable {P : Params} {m r E U d : ℕ} {β : Type} [Fintype β]
  {a : β → Fin r → ℤ} {j : β → Fin r}

/-- An exceptional equation in characteristic p is successful if it
permits the required shared-factor order in every prescribed frame. -/
def good (P : Params) (E U : ℕ) (a : β → Fin r → ℤ) (j : β → Fin r)
    (p : ℕ) [Fact p.Prime] (Q : MvPolynomial (Fin r) (ZMod p)) : Prop :=
  let R := W p P.s (ZMod p)
  ∃ M : β → (Matrix (Fin r) (Fin r) R)ˣ,
    (∀ b x, (M b).val *ᵥ normal (fun i => (a b i : R)) (j b) x = x) ∧
    Axis.Avoid E U M (fun b => loss (a b)) P.σ.rho Q

lemma Schedule.exceptional (h : Schedule P m r (card β) E U d)
    (hj : ∀ b, a b (j b) ≠ 0)
    (ha : ∑ b, Real.exp (-2*expense (a b)) ≤ (4:ℝ)^r) :
    ∃ F : MvPolynomial (Fin r) ℚ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      Descent.Works (good P E U a j) P.s F := by
  have hr := h.rank
  let hr' : NeZero r := ⟨by omega⟩
  suffices H : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ Q : MvPolynomial (Fin r) (ZMod p),
        Q ≠ 0 ∧ Q.IsHomogeneous d ∧ good P E U a j p Q by
    obtain ⟨F,hF,hD,hW⟩ := Descent.descend (good P E U a j) d P.s H
    exact ⟨F,hF,(hD.totalDegree hF).le,hW⟩
  have tall : ∀ᶠ p : ℕ in atTop, ∀ b, (a b (j b)).natAbs < p :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop E,eventually_gt_atTop d,tall]
    with p he hd hm
  intro hp
  have hu (b : β) : IsUnit (a b (j b) : W p P.s (ZMod p)) := by
    rw [W.isUnit_iff, map_intCast, isUnit_iff_ne_zero]
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hv
    have hdiv : p ∣ (a b (j b)).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hv
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (hj b))
      (hm b)) hdiv
  choose M hM using fun b => normal_frame (fun i => (a b i : W p P.s (ZMod p))) (j b) (hu b)
  have hs : 1 < P.s := by have := h.rank_bound; omega
  obtain ⟨Q,hQ,hD,hA⟩ := seed_avoidance hs he hd hr h.length h.harmonic h.unit
    h.cube h.degree h.margin a ha M
  exact ⟨Q,hQ,hD,M,hM,hA⟩

lemma avoided {F : MvPolynomial (Fin r) ℚ} (w : Descent.Works (good P E U a j) P.s F)
    (L : Labels P m r β a j F) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (Q : MvPolynomial (Fin r) (ZMod p)),
      good P E U a j p Q ∧ ∀ t, eval (fun i => (L.y t i : ZMod p)) Q ≠ 0 := by
  let x (t : P.Label) (i : Fin r) : 𝓞 ℚ := L.y t i
  have hx (t : P.Label) : aeval (fun i => (x t i).val) F ≠ 0 := by
    rw [aeval_eq_eval]
    simpa [x] using L.avoids t
  obtain ⟨K,_,_,f,hp⟩ := w _ (fun _ => ℚ) x hx
  refine hp.mono ?_
  rintro p ⟨h,red,Q,hQ,hn⟩
  refine ⟨h,Q,hQ,fun t => ?_⟩
  simpa [Function.comp_def,x] using hn t

end Erdos451.Rates
