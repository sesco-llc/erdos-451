module

public import Rates451.HarmonicTransfer

@[expose] public section

/-!
# Explicit decay at the inverse third logarithm, from the weighted direction bound
-/

noncomputable section
namespace Erdos451.Rates.Harmonic
open Real Filter Asymptotics

def third (k : ℕ) : ℝ := log (log (log (k:ℝ)))

def rate (k : ℕ) := 1 / third k

lemma third_tendsto : Tendsto third atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))))

lemma rate_zero : Tendsto rate atTop (nhds 0) := by
  rw [show rate = third⁻¹ from funext fun k => one_div (third k)]
  exact third_tendsto.inv_tendsto_atTop

lemma logarithms {k : ℕ} (hk : 3 ≤ k) :
    0 < log (log (k:ℝ)) ∧ third k ≤ log (k:ℝ) ∧
    exp (exp (exp (third k))) = k := by
  have hx : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1 < log (k:ℝ) :=
    (lt_log_iff_exp_lt (by linarith)).mpr (by linarith [exp_one_lt_d9])
  have hp := log_pos hl
  have hv : 0 < log (k:ℝ) := by linarith
  refine ⟨hp, (log_le_self hp.le).trans (log_le_self hv.le), ?_⟩
  rw [third, exp_log hp, exp_log hv, exp_log (by linarith : 0 < (k:ℝ))]

lemma log_floor {k : ℕ} (hk : 3 ≤ k) (hx : 4*10^9 ≤ third k) :
    10^30 ≤ log (k:ℝ) := by
  have hp := (logarithms hk).1
  have h := exp_le_exp.mpr hx
  rw [third, exp_log hp] at h
  apply le_trans _ (h.trans (log_le_self (log_natCast_nonneg _)))
  exact le_trans (by norm_num [Nat.factorial])
    (Real.pow_div_factorial_le_exp (4*10^9) (by norm_num) 4)

theorem bound (hd : DirectionBound width) {k : ℕ}
    (hk : 3 ≤ k) (hx : 4*10^9 ≤ third k) :
    log (least k) ≤ 9*10^8*k/third k := by
  obtain ⟨_,hl,he⟩ := logarithms hk
  have h := ready_of_log (by omega : 1 < k) (log_floor hk hx)
  let M := ⌈third k / 10^8⌉₊
  have hp : 0 < third k := by linarith
  have hb : third k / 10^8 ≤ (M:ℝ) := Nat.le_ceil _
  have hm : 32 ≤ M := by
    exact_mod_cast (show 32 ≤ (M:ℝ) by linarith)
  have hu : (M:ℝ) ≤ 2*log k := by
    have hv : (M:ℝ) < third k / 10^8 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hs : Ceiling.threshold M ≤ k := by
    exact Nat.cast_le.mp ((threshold_le hx).trans he.le)
  apply (transfer hd h hm hu hs).trans
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) hb).trans
  exact le_of_eq (by field_simp)

theorem decay (hd : DirectionBound width) :
    (fun k : ℕ => log (least k) / k) =O[atTop] rate := by
  refine isBigO_iff.mpr ⟨9*10^8,?_⟩
  filter_upwards [eventually_ge_atTop 3,third_tendsto.eventually
    (eventually_ge_atTop (4*10^9))] with k hk hx
  have hp : 0 < (k:ℝ) := by positivity
  have hq := log_natCast_nonneg (least k)
  have ht : 0 < third k := by linarith
  have hr : 0 ≤ rate k := by unfold rate; positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hr,
    abs_of_nonneg (div_nonneg hq hp.le)]
  rw [div_le_iff₀ hp]
  exact (bound hd hk hx).trans_eq (by unfold rate; ring)

end Erdos451.Rates.Harmonic
