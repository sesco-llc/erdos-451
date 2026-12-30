module

public import Rates451.Costs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Uniform thresholds up to twice the logarithm

The numerical threshold is deliberately coarse. It allows both the
logarithm of the modulus and the logarithm of the permitted count
to be at least the square root of k in the nontrivial case.
-/

noncomputable section
namespace Erdos451.Rates

open Real Filter

def slack (k : ℕ) := 10000000 * log (k:ℝ)^7

structure Ready (k : ℕ) : Prop where
  pos : 1 < k
  one : 1 ≤ log (k:ℝ)
  power : slack k ^ 2 ≤ k

variable {k M : ℕ}

lemma ready_of_log (hk : 1 < k) (hl : 10^30 ≤ log (k:ℝ)) : Ready k := by
  have hp : 0 < (k:ℝ) := by positivity
  have hu : 1 ≤ log (k:ℝ) := by linarith
  refine ⟨hk,hu,?_⟩
  have h := Real.pow_div_factorial_le_exp (log (k:ℝ)) (by linarith) 15
  rw [Real.exp_log hp] at h
  apply le_trans _ h
  unfold slack
  rw [le_div_iff₀ (by positivity)]
  have hf : (15).factorial = 1307674368000 := by decide
  rw [hf]
  push_cast
  have hv : (10000000:ℝ)^2 * 1307674368000 ≤ log (k:ℝ) := by linarith
  linarith only [mul_le_mul_of_nonneg_right hv
    (by positivity : 0 ≤ log (k:ℝ)^14)]

theorem ready_eventually : ∀ᶠ k : ℕ in atTop, Ready k := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact ((eventually_gt_atTop 1).and (ht.eventually (eventually_ge_atTop (10^30)))).mono
    fun _ h => ready_of_log h.1 h.2

lemma Ready.range (h : Ready k) : 10000000 * log (k:ℝ)^2 ≤ slack k := by
  have hu : log (k:ℝ)^2 ≤ log (k:ℝ)^7 := pow_le_pow_right₀ h.one (by decide)
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

lemma Ready.basic (h : Ready k) : 10000000 ≤ slack k := by
  have h₂ := one_le_pow₀ h.one (n:=2)
  exact le_trans (by linarith only [h₂]) h.range

lemma Ready.slack_root (h : Ready k) : slack k ≤ √(k:ℝ) := by
  have he := sqrt_sq (by linarith [h.basic] : 0 ≤ slack k)
  exact he.ge.trans (sqrt_le_sqrt h.power)

lemma Ready.le (h : Ready k) : slack k ≤ k := by nlinarith [h.basic,h.power]

lemma Ready.root (h : Ready k) : 1 ≤ √(k:ℝ) := by linarith [h.slack_root,h.basic]

lemma Ready.scale (h : Ready k) (hu : (M:ℝ) ≤ 2*log k) : 32*M^2 ≤ k := by
  have ht : (M:ℝ)^2 ≤ (2*log (k:ℝ))^2 := by gcongr
  have hc := h.range.trans h.le
  exact_mod_cast (by nlinarith : 32*(M:ℝ)^2 ≤ k)

lemma Ready.mass (h : Ready k) (hm : 1 ≤ M) (hu : (M:ℝ) ≤ 2*log k) :
    √(k:ℝ) ≤ (k:ℝ)/M := by
  have hs : (M:ℝ) ≤ slack k := by nlinarith [h.one,h.range]
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hs.trans h.slack_root) (sqrt_nonneg _)).trans
    (mul_self_sqrt (Nat.cast_nonneg k)).le

lemma Ready.cost (h : Ready k) (hm : 1 ≤ M) (hu : (M:ℝ) ≤ 2*log k) :
    √(k:ℝ) ≤ budget k M := by
  have hp : (1:ℝ) < k := by exact_mod_cast h.pos
  have he : 0 < log (2*(k:ℝ)) := log_pos (by linarith)
  have hl : log (2*(k:ℝ)) ≤ 2 * log (k:ℝ) := by
    rw [log_mul (by norm_num) (by linarith)]
    linarith [h.one,log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hx : 8192*(M:ℝ)^6 * log (2*(k:ℝ)) ≤ slack k := by
    have hq := h.one
    calc
      _ ≤ 8192*(2*log (k:ℝ))^6*(2*log k) := by gcongr
      _ ≤ _ := by
        unfold slack
        linarith [pow_nonneg (log_natCast_nonneg k) 7]
  rw [budget,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hx.trans h.slack_root) (sqrt_nonneg _)).trans
    (mul_self_sqrt (Nat.cast_nonneg k)).le

lemma Ready.large (h : Ready k) (hm : 1 ≤ M) (hu : (M:ℝ) ≤ 2*log k) : Large k M :=
  ⟨hm,h.scale hu,le_trans (by linarith [h.basic,h.slack_root]) (h.cost hm hu)⟩

end Erdos451.Rates
