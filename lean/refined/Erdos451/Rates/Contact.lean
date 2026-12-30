module

public import Erdos451.Rates.Reserve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reserve in the varying contact estimate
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

open Sampling

private lemma coefficient_loss {t r e s : ℝ}
    (hr : 0 < r) (he : 0 ≤ e) (hs : 0 < s) (ht : t+1 = r) (ht' : 0 ≤ t)
    (hh : 2*(e+s)*r ≤ s^3) :
    (t-1)/r - t/e + (e+s)*(2*(1/s^3)) ≤ 1 := by
  have hp : (e+s)*(2*(1/s^3)) ≤ 1/r := by
    rw [← mul_assoc, ← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by positivity) hr).mpr (by linarith only [hh])
  have h₀ := div_nonneg ht' he
  have h₁ : (t-1)/r + 1/r ≤ 1 := by rw [← add_div,div_le_one hr]; linarith only [ht]
  linarith only [hp,h₀,h₁]

private lemma reserve_loss {r h w : ℝ}
    (hr : 0 < r) (hh : r ≤ h) (hw : 0 ≤ w) :
    3 * (160*r + 16*h + 8*w) ≤ (528*r+24*w)/r^2 * (r*(h+33)) := by
  have he : (528*r+24*w)/r^2 * (r*(h+33)) = (528*r+24*w)*(h+33)/r := by
    field_simp
  rw [he, le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_right hh hr.le, mul_le_mul_of_nonneg_right hh hw,
    mul_nonneg hr.le hw, sq_nonneg r, hr, hw]

private lemma transfer_order {t r e s w H A : ℝ}
    (hc : (t-1)/r - t/e + (e+s)*(2*(1/s^3)) ≤ 1)
    (hh : 3 * H ≤ w/r^2 * A) {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ A) :
    ((t-1)/r - t/e - w/r^2 + (e+s)*(2*(1/s^3))) * (A*x) ≤ A*x - 3*H*x := by
  have h₁ := mul_le_mul_of_nonneg_right hc ha
  rw [← mul_assoc, ← sub_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hh,h₁]) hx

lemma contact_order {r m E p : ℕ} (hr : 2 ≤ r) (he : r ≤ ceilOdd m)
    (hm : 2*(E+(m+1))*(r*(10*E+2)) ≤ (m+1)^3)
    (v : Fin r → ℤ) {u : Fin r → ℕ} (hu : Axis.Pattern E u) :
    (((↑(∑ i, u i) - 1) / (r:ℝ) - (↑(∑ i, u i):ℝ) / E -
       loss v / (r:ℝ)^2 + (E+(↑(m+1):ℝ))*(2*(1/(↑(m+1):ℝ)^3))) * degreeCap m p r) ≤
    degreeCap m p r - 3 * allowance m v * (((m+1)^3 * p^m : ℕ) : ℝ) := by
  have hr' : 0 < (r:ℝ) := by positivity
  have hw : 2*(E+(m+1))*r ≤ (m+1)^3 :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (show 0 < 10*E+2 by omega))).trans hm
  unfold degreeCap
  apply transfer_order _ _ (by positivity) (by positivity)
  · apply coefficient_loss hr' (by positivity) (by positivity) _ (by positivity)
    · exact_mod_cast hw
    · exact_mod_cast (hu.2.2.trans (Fintype.card_fin r))
  · exact reserve_loss hr' (Nat.cast_le.mpr he) (expense_nonneg _)

end Erdos451.Rates
