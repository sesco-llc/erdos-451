module

public import Erdos451.Rates.Plan
public import Rates451.AxisCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Only the direction itself has a positive quota
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates

open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.ABC.Effective MvPolynomial

namespace Labels

variable {P : Params} {m r E U d : ℕ} {β : Type} [Fintype β] [DecidableEq β]
  {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
  (L : Labels P m r β a j F)


lemma other_mass (he : 0 < E) (b : β) {u : Factor β r} (hne : u ≠ (b,none)) :
    (L.plan he).mass b u ≤ 1 := by
  rcases u with ⟨c,_|i⟩
  · have h : c ≠ b := by simpa using hne
    simp [WeightedPlan.mass,plan,multiplicity,index,h]
  · by_cases h : c = b
    · subst c
      simp [WeightedPlan.mass,plan,multiplicity,index]
    · simp [WeightedPlan.mass,plan,multiplicity,index,h]

lemma quota_pattern (he : 0 < E) (T : ℕ) (b : β) (u : Factor β r)
    (hq : 0 < (L.plan he).quota T b u) :
    Axis.Pattern E ((L.plan he).mult u ∘ index b) := by
  have hu : u = (b,none) := by
    by_contra h
    have h₁ : ((L.plan he).mass b u:ℝ) ≤ 1 := by exact_mod_cast L.other_mass he b h
    have h₂ := Nat.pos_of_floor_pos hq
    refine h₂.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
    apply sub_nonpos_of_le
    apply le_trans _ (div_nonneg ((L.plan he).loss_nn _) (sq_nonneg _))
    exact sub_nonpos_of_le ((div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
      (by positivity))
  subst u
  refine ⟨fun _ => (L.plan he).mult_le ..,
    fun _ => Labels.mult_le (j:=j) (by decide : 0 < 1) _ _,?_⟩
  change (L.plan he).mass b (b,none) + 1 = Fintype.card (Fin r)
  rw [Fintype.card_fin,L.mass_core]
  have := (j b).isLt
  omega

end Labels
end Erdos451.Rates
