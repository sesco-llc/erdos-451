module

public import Erdos451.Rates.Norm
public import Erdos451.Rates.Totals
import Mathlib.Tactic.LinearCombination

/-!
# Placewise savings from the shared normal factors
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
open OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix

private lemma quota_bound {r T J w : ℝ} {q : ℕ}
    (hr : 0 < r) (ht : 0 ≤ T)
    (hq : T * ((r-1-1)/r - (r-1)/r^2 - w/r^2) < q + 1)
    (hj : 3*J + 1 ≤ T / r) :
    (1 - 4/r - w/r^2) * T ≤ q - 3*J := by
  have he : (1 - 4/r - w/r^2) * T + T / r ≤ T * ((r-1-1)/r - (r-1)/r^2 - w/r^2) := by
    field_simp
    linarith
  linarith only [hq,hj,he]

private lemma earn {m s : ℝ} (hm : 2 ≤ m) (hs : 10000*m ≤ s) :
    1 + 10/s + 1/s ≤ (1 - (4+10^4)/(40000*m)) * (1 + 1/(3*m)) := by
  have hm' : 0 < m := by linarith
  have hs' : 0 < s := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs hm'.le,
    mul_le_mul_of_nonneg_right hm hs'.le]

variable {P : Params} {m r E U d : ℕ} {β : Type} [Fintype β] [DecidableEq β]
  {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
  (h : Schedule P m r (card β) E U d) (L : Labels P m r β a j F)

namespace Schedule

lemma copies (b : β) :
    (1 - 4/(r:ℝ) - loss (a b)/(r:ℝ)^2) * P.T ≤ L.remaining h.cap_pos b := by
  let q := (L.plan h.cap_pos).quota P.T b (b,none)
  have hr := h.rank
  have hj : 3 * (order P : ℝ) + 1 ≤ P.T / (r:ℝ) :=
    (Limits.jet_cost P).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by positivity) (Nat.cast_le.mpr h.rank_bound))
  have hq : (P.T:ℝ) * (((r:ℝ)-1-1)/r - ((r:ℝ)-1)/(r:ℝ)^2 - loss (a b)/(r:ℝ)^2) < q + (1:ℝ) := by
    unfold q WeightedPlan.quota
    rw [L.mass_core,Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
    have he : (E:ℝ) = (r:ℝ)^2 := by exact_mod_cast h.cap
    rw [he]
    exact Nat.lt_floor_add_one _
  refine (quota_bound (by positivity) (Nat.cast_nonneg _) hq hj).trans ?_
  rw [sub_le_iff_le_add]
  exact_mod_cast (show q ≤ L.remaining h.cap_pos b + 3 * order P by
    unfold q Labels.remaining WeightedPlan.quota'
    omega)

lemma saving (hl : Light a L.G) :
    (1 + 10 / (P.s:ℝ)) * (P.T * P.H) ≤
      (∑ b, log (L.divisor h.cap_pos b)) - P.σ.zeta * P.height none := by
  have hm : (2:ℝ) ≤ m := by exact_mod_cast h.complexity
  have hs : 10000 * (m:ℝ) ≤ P.s := by exact_mod_cast h.height_room
  have hr : (4:ℝ)+10^4 ≤ r := by
    rw [h.dimension]
    push_cast
    linarith
  have hc : 0 ≤ 1 - (4+10^4)/(r:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hr)
  rw [le_sub_iff_add_le, Params.height, Scale.zeta]
  change _ + 1/(P.s:ℝ) * (P.T * P.H) ≤ _
  rw [← add_mul]
  calc
    _ ≤ (1-(4+10^4)/(r:ℝ)) * (1+1/(3*(m:ℝ))) * (P.T*P.H) := by
      apply mul_le_mul_of_nonneg_right _ (P.height_pos none).le
      rw [h.dimension]
      push_cast
      exact earn hm hs
    _ = ((1-(4+10^4)/(r:ℝ))*P.T) * ((1+1/(3*(m:ℝ)))*P.H) := by ring
    _ ≤ ((1-(4+10^4)/(r:ℝ))*P.T) * ∑ b, log (L.G b) :=
      mul_le_mul_of_nonneg_left L.saving (mul_nonneg hc (Nat.cast_nonneg _))
    _ ≤ ∑ b, ((1 - 4/(r:ℝ) - loss (a b)/(r:ℝ)^2)*P.T) * log (L.G b) := by
      unfold Light at hl
      have hp : 0 < (r:ℝ) := by linarith only [hr]
      have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ (P.T:ℝ)/r^2 by positivity)
      calc
        _ = ((1 - 4/(r:ℝ))*P.T) * ∑ b, log (L.G b)
            - (P.T:ℝ)/r^2 * (10^4*r * ∑ b, log (L.G b)) := by field_simp; ring
        _ ≤ ((1 - 4/(r:ℝ))*P.T) * ∑ b, log (L.G b)
            - (P.T:ℝ)/r^2 * (∑ b, loss (a b) * log (L.G b)) :=
          sub_le_sub_left hh _
        _ = _ := by
          rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [Labels.divisor,Nat.cast_pow,log_pow]
      exact mul_le_mul_of_nonneg_right (h.copies L b)
        (log_nonneg (Nat.one_le_cast.mpr (L.positive b)))

end Schedule

end Erdos451.Rates
