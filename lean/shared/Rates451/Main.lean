module

public import Rates451.Reciprocal
public import Erdos451.Rates.Main

@[expose] public section

/-!
# A quantitative upper bound in Erdős problem 451
-/
noncomputable section
namespace Erdos451

open Real Filter Asymptotics
open Rates

theorem rate_directions : DirectionBound Harmonic.width :=
  weighted_bound Harmonic.fits

/-- An absolute upper bound with an explicit threshold. -/
theorem erdos_451.explicit {k : ℕ} (hk : 3 ≤ k) (hx : 4*10^9 ≤ log (log (log (k:ℝ)))) :
    log (least k) ≤ 9*10^8*k/log (log (log (k:ℝ))) :=
  Harmonic.bound rate_directions hk hx

theorem erdos_451.relative_rate :
    (fun k : ℕ => log (least k) / k) =O[atTop]
      (fun k : ℕ => 1 / log (log (log (k:ℝ)))) :=
  Harmonic.decay rate_directions

theorem erdos_451.rate_zero :
    Tendsto (fun k : ℕ => 1 / log (log (log (k:ℝ)))) atTop (nhds 0) :=
  Harmonic.rate_zero

theorem erdos_451.quantitative :
    (fun k : ℕ => log (least k)) =O[atTop]
      (fun k : ℕ => (k:ℝ) / log (log (log (k:ℝ)))) := by
  refine isBigO_iff.mpr ⟨9*10^8,?_⟩
  filter_upwards [eventually_ge_atTop 3,Harmonic.third_tendsto.eventually
    (eventually_ge_atTop (4*10^9))] with k hk hx
  have ht : 0 < log (log (log (k:ℝ))) := zero_lt_one.trans_le
    ((by norm_num : (1:ℝ) ≤ 4*10^9).trans hx)
  have hp : 0 ≤ (k:ℝ) / log (log (log (k:ℝ))) := by positivity
  simp only [Real.norm_eq_abs,abs_of_nonneg (log_natCast_nonneg _),abs_of_nonneg hp]
  rw [← mul_div_assoc]
  exact erdos_451.explicit hk hx

end Erdos451
