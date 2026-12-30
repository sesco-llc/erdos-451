module

public import Sampling.Moment
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting the base exponents

One row can use a long interval of base exponents. For all other rows together
we bound the sum of the exponents. The exponential test costs only a constant
per row in addition to the length used for the coefficients.
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Sampling

open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial Real

variable {α : Type} [Fintype α] {R B : ℕ}

lemma geometric_sum (B : ℕ) (hR : 0 < R) :
    ∑ j : Fin B, exp (- (j.val:ℝ) / (4 * R)) ≤ 5 * R := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  let x := 1 / (4 * (R:ℝ))
  have hx : 0 < x := by unfold x; positivity
  have he : exp (-x) < 1 := by rw [exp_lt_one_iff]; linarith only [hx]
  have hu : exp (-x) * (1+x) ≤ 1 := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one, add_comm]
    exact add_one_le_exp _
  have hm := mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ 4 * R by positivity)
  have h1 : x * (4 * (R:ℝ)) = 1 := one_div_mul_cancel (by positivity)
  have hv : (4 * (R:ℝ) + 1) * exp (-x) ≤ 4 * R := by
    rw [mul_assoc, add_mul, one_mul, h1, mul_comm] at hm
    exact hm
  calc
    _ = ∑ j ∈ Finset.range B, exp (-x) ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_nat_mul]
      unfold x
      congr 1
      ring
    _ ≤ 4 * (R:ℝ) + 1 := by
      rw [geom_sum_eq he.ne, div_le_iff_of_neg (sub_neg.mpr he)]
      linarith only [hv, pow_nonneg (exp_pos (-x)).le B]
    _ ≤ _ := by linarith

variable [DecidableEq α]

def baseOutside (i : α) (u : α → Fin B) : ℝ :=
  ∑ a : α, if a = i then 0 else (u a).val

lemma bases_sum (i : α) (hR : 0 < R) (B : ℕ) :
    ∑ u : α → Fin B, exp (- baseOutside i u / (4 * R)) ≤
      (5 * (R:ℝ)) ^ (Fintype.card α - 1) * B := by
  let f : α → Fin B → ℝ := fun a j =>
    exp (- (if a = i then 0 else (j.val:ℝ)) / (4 * R))
  have hp : ∑ u : α → Fin B, exp (- baseOutside i u / (4 * R)) =
      ∏ a : α, ∑ j : Fin B, f a j := by
    rw [Fintype.prod_sum f]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [baseOutside, ← Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
    simp only [f, div_eq_mul_inv]
  rw [hp, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hi : ∑ j : Fin B, f i j = (B:ℝ) := by simp [f]
  rw [hi]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ ∏ _a ∈ Finset.univ.erase i, (5 * (R:ℝ)) := by
      gcongr with a ha
      have ha' := (Finset.mem_erase.mp ha).1
      simpa only [f, ite_eq_right ha'] using geometric_sum B hR
    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                      Finset.card_univ]

def lengthBound (r c R : ℕ) := 2 * (r * (c + 33) * R) + 1

lemma long_bound (r c : ℕ) (hR : 0 < R) :
    (lengthBound r c R : ℝ) ≤ exp (r + c + 7) * R := by
  have hc : (c:ℝ) + 33 ≤ 33 * exp c := by
    linarith [Real.add_one_le_exp c, show (0:ℝ) ≤ c by positivity]
  have hr : (r:ℝ) ≤ exp r := by linarith [Real.add_one_le_exp r]
  have ha : (67:ℝ) ≤ exp 7 := by
    rw [show (7:ℝ) = (7:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (67:ℝ) ≤ 2^7)
      (pow_le_pow_left₀ (by norm_num) two_le_exp_one 7)
  have hb : (1:ℝ) ≤ exp r * exp c * R := by
    have hu : (1:ℝ) ≤ R := by exact_mod_cast hR
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_exp (by positivity))
        (one_le_exp (by positivity))) hu
  rw [lengthBound, exp_add, exp_add]
  push_cast
  calc
    _ ≤ 2 * (exp r * (33 * exp c) * R) + exp r * exp c * R := by gcongr
    _ = exp r * exp c * 67 * R := by ring
    _ ≤ _ := by gcongr

lemma bases_product (i : α) (c : ℕ) (hR : 0 < R) :
    ∑ u : α → Fin (lengthBound (Fintype.card α) c R), exp (- baseOutside i u / (4 * R)) ≤
      (R:ℝ) ^ Fintype.card α * exp (4 * Fintype.card α + c + 7) := by
  have hn := Fintype.card_pos_iff.mpr (⟨i⟩ : Nonempty α)
  have h5 : (5:ℝ) ≤ exp 3 := by
    rw [show (3:ℝ) = (3:ℕ) * (1:ℝ) by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (5:ℝ) ≤ 2^3)
      (pow_le_pow_left₀ (by norm_num) two_le_exp_one 3)
  apply le_trans (bases_sum i hR _)
  calc
    _ ≤ exp ((Fintype.card α:ℝ)*3) * (R:ℝ) ^ (Fintype.card α - 1) *
        (exp (Fintype.card α + (c:ℝ) + 7) * R) := by
      rw [mul_pow, exp_nat_mul]
      apply mul_le_mul _ (long_bound _ _ hR) (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ (by norm_num) h5 _).trans
        (pow_le_pow_right₀ (one_le_exp (by norm_num)) (Nat.sub_le _ _))
    _ = _ := by
      have hm : (R:ℝ) ^ (Fintype.card α - 1) * R = R ^ Fintype.card α := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [show (4*(Fintype.card α:ℝ)+c+7) = Fintype.card α*3 +
        (Fintype.card α+(c:ℝ)+7) by ring, exp_add ((Fintype.card α:ℝ)*3), ← hm]
      ring

end Erdos451.Rates.Sampling

