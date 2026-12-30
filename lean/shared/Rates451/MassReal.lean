module

public import Rates451.WindowMass

@[expose] public section

/-!
# A lower bound for the logarithm of the modulus in the active range
-/

noncomputable section
namespace Erdos451.Rates
open Real Fourier
variable {k M : ℕ}

lemma Ready.eight (h : Ready k) : 8 ≤ k := by
  have ht : (8:ℝ) ≤ k := by linarith [h.basic,h.le]
  exact_mod_cast ht

lemma Ready.tiny (h : Ready k) :
    log (k:ℝ) + (Nat.sqrt (2*k):ℝ) * log (2*(k:ℝ)) ≤ (k:ℝ)/100 := by
  have h₁ := h.range.trans h.slack_root
  have h₂ := h.one
  have h₃ : (Nat.sqrt (2*k):ℝ) ≤ 2*√(k:ℝ) := by
    apply le_trans Real.nat_sqrt_le_real_sqrt
    push_cast
    rw [sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right
      ((sqrt_le_left (by norm_num)).mpr (by norm_num)) (sqrt_nonneg _)
  have hk := h.pos
  have hl : log (2*(k:ℝ)) ≤ 2*log k := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_two_lt_d9]
  have hs : 500 * log (k:ℝ) ≤ √(k:ℝ) := by nlinarith
  have ht := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (k:ℝ))
  rw [mul_self_sqrt (by positivity)] at ht
  have hu := mul_le_mul h₃ hl (log_nonneg (by
    have : (1:ℝ) < k := by exact_mod_cast hk
    linarith)) (by positivity)
  linarith [h.root,mul_le_mul_of_nonneg_right h.root (log_natCast_nonneg k)]

lemma Ready.window_mass (h : Ready k) : (k:ℝ)/4 < log (modulus (primeWindow k):ℝ) := by
  have hk := h.eight
  have hp : (0:ℝ) < k := by positivity
  have hm : 0 < (modulus (primeWindow k):ℝ) := by
    exact_mod_cast (Finset.prod_pos (s:=primeWindow k) (f:=id)
      (fun _ h => (mem_primeWindow.mp h).2.2.pos) :
      (0:ℕ) < ∏ p ∈ primeWindow k, p)
  have hb := (Nat.four_pow_lt_mul_centralBinom k (by omega)).trans_le
    (Nat.mul_le_mul_left k (binomial_upper k (by omega)))
  have hu := log_lt_log (by positivity : (0:ℝ) < ((4^k:ℕ):ℝ)) (Nat.cast_lt.mpr hb)
  push_cast at hu
  rw [log_pow,log_mul (by positivity) (by positivity), log_mul (by positivity) hm.ne',
    log_mul (by positivity) (by positivity),log_pow,log_pow] at hu
  have hf : (1:ℝ) ≤ log 4 := by
    rw [le_log_iff_exp_le (by norm_num)]
    linarith [exp_one_lt_d9]
  have ht : 3*(((2*k/3:ℕ):ℝ)) ≤ 2*k := by exact_mod_cast (by omega : 3*(2*k/3) ≤ 2*k)
  linarith [h.tiny,mul_le_mul_of_nonneg_right ht (zero_le_one.trans hf),
    mul_le_mul_of_nonneg_left hf hp.le]

theorem Ready.active (h : Ready k) (hm : 21 ≤ M) : (k:ℝ)/M < exponent k M := by
  have he : 21 ≤ (M:ℝ) := by exact_mod_cast hm
  have hs : ((smallPart k M):ℝ)*(modulus (primes k M):ℝ) =
      (modulus (primeWindow k):ℝ) := by
    rw [← Nat.cast_mul,smallPart,modulus,modulus,Finset.prod_sdiff (subset k M)]
  have hp : 0 < ((smallPart k M):ℝ) := by
    unfold smallPart
    exact_mod_cast Finset.prod_pos (s:=primeWindow k \ primes k M) (f:=id)
      (fun _ h => (mem_primeWindow.mp (Finset.mem_sdiff.mp h).1).2.2.pos)
  have hw := h.window_mass
  rw [← hs,log_mul hp.ne' (exponent_pos k M).ne'] at hw
  have hu := log_le_log hp (upper_part (by omega : 1 ≤ M))
  rw [log_exp] at hu
  have hv : (k:ℝ)/M ≤ k/21 := div_le_div_of_nonneg_left (by positivity) (by norm_num) he
  have hk : (0:ℝ) < k := by exact_mod_cast zero_lt_one.trans h.pos
  unfold exponent
  rw [show 4*(1/(M:ℝ))*k = 4*((k:ℝ)/M) by ring] at hu
  linarith

end Erdos451.Rates
