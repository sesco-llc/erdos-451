module

public import Erdos451.FourierExpansion

@[expose] public section

/-!
# Explicit Fourier constants with a variable width and exponent

No lower bound exponential in M or A is needed for the size of a prime.
-/

noncomputable section

namespace Erdos451.Rates

open Finset Real Fourier

/-- A relative width of 4/A suffices. M is the reciprocal of the exponent. -/
def saving (A M : ℕ) : ℝ := 1 / (512 * (M:ℝ) * A^2)

/-- Large labels are held fixed above this cutoff. -/
def cutoff (A M : ℕ) := 2048 * M * A^4

/-- Number of summands used to damp the distant frequencies. -/
def repetitions (A d : ℕ) := 2 + (1+8*A^2)*d

variable {A M d : ℕ}

lemma repetitions_pos (A d : ℕ) : 1 ≤ repetitions A d := by unfold repetitions; omega

lemma saving_pos (ha : 1 ≤ A) (hm : 1 ≤ M) : 0 < saving A M := by
  unfold saving
  positivity

lemma quotient (ha : 1 ≤ A) : 4*(A:ℝ)^2 / rho A ≤ 8*(A:ℝ)^2 := by
  rw [div_le_iff₀ (rho_pos ha)]
  linarith [mul_le_mul_of_nonneg_left (rho_lower ha) (sq_nonneg (A:ℝ))]

lemma sufficient_power (ha : 1 ≤ A) (d : ℕ) :
    4*(total A 0)^d ≤ (2:ℝ)^(repetitions A d) := by
  have hu : total A 0 ≤ (2:ℝ)^(1+8*A^2) := by
    have h1 := @Nat.lt_two_pow_self (1+8*A^2)
    have h : 1+8*(A:ℝ)^2 ≤ (2:ℝ)^(1+8*A^2) := by exact_mod_cast h1.le
    simp only [total,Nat.cast_zero,zero_add,div_one]
    exact (add_le_add_right (quotient ha) 1).trans h
  rw [repetitions,pow_add,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (total_one ha 0)) hu d) (by norm_num)

lemma low_label (ha : 1 ≤ A) (hm : 1 ≤ M) :
    base A (1/M) ≤ exp (-4*saving A M) := by
  rw [base,rpow_def_of_pos (rho_pos ha),exp_le_exp]
  apply (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (rho_pos ha))
    (by positivity : 0 ≤ (1/(M:ℝ))/2)).trans
  unfold rho radius saving
  have h₁ : 0 < (A:ℝ) := by positivity
  have h₂ : 0 < (M:ℝ) := by positivity
  field_simp
  norm_num

lemma high_label (ha : 1 ≤ A) (hm : 1 ≤ M) :
    total A (cutoff A M) ≤ exp (2*saving A M) := by
  apply le_trans _ (add_one_le_exp _)
  rw [total,add_comm]
  apply add_le_add_left
  apply (div_le_div_of_nonneg_right (quotient ha) (by positivity)).trans
  have h₁ : 0 < (A:ℝ) := by positivity
  have h₂ : 0 < (M:ℝ) := by positivity
  apply (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 8*A^2)
    (by unfold cutoff; positivity : 0 < (cutoff A M:ℝ))
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))).trans
  unfold saving cutoff
  push_cast
  field_simp
  norm_num

lemma amplification (ha : 1 ≤ A) (hm : 1 ≤ M) {C : ℝ}
    (hs : C ≤ exp (d*saving A M)) (hd : 4 ≤ d*saving A M) :
    C * (base A (1/M) * total A (cutoff A M))^d ≤ 1/4 := by
  have h₁ := zero_le_one.trans (total_one ha (cutoff A M))
  have h₂ := base_pos ha (1/M)
  calc
    _ ≤ exp (d*saving A M) * (exp (-4*saving A M)*exp (2*saving A M))^d := by
      exact mul_le_mul hs (pow_le_pow_left₀ (mul_nonneg h₂.le h₁)
        (mul_le_mul (low_label ha hm) (high_label ha hm) h₁ (exp_pos _).le) d)
        (by positivity) (exp_pos _).le
    _ = exp (-(d*saving A M)) := by
      rw [← exp_add,← exp_nat_mul,← exp_add]
      congr 1
      ring
    _ ≤ _ := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (d*saving A M)])

end Erdos451.Rates
