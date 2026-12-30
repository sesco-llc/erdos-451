module

public import Rates451.Bill

@[expose] public section

/-!
# The saving with local Fourier tests
-/

noncomputable section
namespace Erdos451.Rates.Weighted
open Real Fourier

variable {A M d : ℕ}

lemma sufficient_power (d : ℕ) :
    4*(totalCost A 0)^d ≤ (2:ℝ)^(repetitions A d) := by
  have hu : totalCost A 0 ≤ (2:ℝ)^(1+8*A^2) := by
    have h1 := @Nat.lt_two_pow_self (1+8*A^2)
    have h : 1+8*(A:ℝ)^2 ≤ (2:ℝ)^(1+8*A^2) := by exact_mod_cast h1.le
    simp only [totalCost,Nat.cast_zero,zero_add,div_one]
    exact h
  rw [repetitions,pow_add,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (cost_one A 0)) hu d) (by norm_num)

lemma high_label (ha : 1 ≤ A) (hm : 1 ≤ M) :
    totalCost A (cutoff A M) ≤ exp (2*saving A M) := by
  apply le_trans _ (add_one_le_exp _)
  rw [totalCost,add_comm]
  apply add_le_add_left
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
    C * (base A (1/M) * totalCost A (cutoff A M))^d ≤ 1/4 := by
  have h₁ := zero_le_one.trans (cost_one A (cutoff A M))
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

end Erdos451.Rates.Weighted
