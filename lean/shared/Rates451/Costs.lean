module

public import Rates451.Setup

@[expose] public section

/-!
# Costs of the prime window and the search interval
-/

noncomputable section

namespace Erdos451.Rates

open Finset Real Fourier

variable {M k : ℕ}

lemma exponent_card (k M : ℕ) :
    exponent k M ≤ (primes k M).card * log (2*(k:ℝ)) := by
  have hu : (modulus (primes k M):ℝ) ≤ (2*(k:ℝ))^(primes k M).card := by
    have hv := prod_le_pow_card (primes k M) id (2*k)
      (fun _ hp => (mem_primeWindow.mp (subset k M hp)).2.1.le)
    exact_mod_cast hv
  exact (log_le_log (exponent_pos k M) hu).trans (by rw [log_pow])

lemma Large.budget_le (h : Large k M) (hl : (k:ℝ)/M < exponent k M) :
    budget k M ≤ (primes k M).card * saving (scale M) M := by
  have hm := h.pos
  have hk := h.lower
  have hm' : (0:ℝ) < M := by positivity
  have hk' : (1:ℝ) < 2*(k:ℝ) := by exact_mod_cast (by omega : 1 < 2*k)
  have hp := log_pos hk'
  have hv := hl.le.trans (exponent_card k M)
  rw [budget, saving_formula]
  field_simp
  field_simp at hv
  rw [mul_comm 2 (k:ℝ)] at hp
  exact (div_le_iff₀ hp).mpr hv

lemma Large.power (h : Large k M) (hl : (k:ℝ)/M < exponent k M) :
    2 ≤ (modulus (primes k M):ℝ)^((1/(M:ℝ))/2) := by
  rw [rpow_def_of_pos (exponent_pos k M)]
  have hm := h.pos
  have hk : 32*(M:ℝ)^2 ≤ k := by exact_mod_cast h.size
  apply le_trans _ (add_one_le_exp _)
  have ht : 1 ≤ (k:ℝ)/M * ((1/(M:ℝ))/2) := by
    field_simp
    nlinarith
  change 2 ≤ exponent k M * _ + 1
  linarith [mul_le_mul_of_nonneg_right hl.le (by positivity : 0 ≤ (1/(M:ℝ))/2)]

lemma Large.repeat_bound (h : Large k M) :
    repetitions (scale M) (primes k M).card ≤ 20*k^3 := by
  have hk := h.lower
  have hm := h.size
  have h₁ : scale M ≤ k := by unfold scale; omega
  have h₂ : 1 ≤ k^2 := by nlinarith
  have h₃ : 1 ≤ k^3 := by exact pow_pos (by omega : 0 < k) 3
  calc
    _ ≤ 2 + (1+8*k^2)*(2*k) := by
      unfold repetitions
      have hd := card_le k M
      gcongr
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right k h₂]

def span (k M : ℕ) := ⌈2*(modulus (primes k M):ℝ)^(1/(M:ℝ))⌉₊

lemma Large.span_le (h : Large k M) :
    (span k M:ℝ) ≤ 3 * exp (4*(1/(M:ℝ))*k) := by
  have hm := h.pos
  have hu : (modulus (primes k M):ℝ)^(1/(M:ℝ)) ≤ exp (4*(1/(M:ℝ))*k) := by
    rw [rpow_def_of_pos (exponent_pos k M),exp_le_exp]
    have he := mul_le_mul_of_nonneg_right (exponent_le k M)
      (show (0:ℝ) ≤ 1/M by positivity)
    unfold exponent at he
    linarith
  unfold span
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  have hp := one_le_exp (by positivity : 0 ≤ 4*(1/(M:ℝ))*k)
  linarith

end Erdos451.Rates
