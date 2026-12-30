module

public import Rates451.Weighted

@[expose] public section

/-!
# Transfer from the weighted count to the logarithm of the minimum
-/

noncomputable section
namespace Erdos451.Rates.Weighted

open Finset Real Fourier

/-- This condition includes only integers with a bounded total cost of their labels. -/
def Good (k M : ℕ) : Prop :=
  Lists (primes k M) (unit (primes k M) (fun _ => multiplier k M))
    (labelBound M) M (exp (budget k M))

variable {k M : ℕ}

lemma find (h : Large k M) (hr : Ready k) (hlow : 32 ≤ M) (hx : Good k M) :
    ∃ m : ℕ, 1 ≤ m ∧ (m:ℝ) ≤ 60*k^3*exp (4*(1/(M:ℝ))*k) ∧
      ∀ p ∈ primes k M, k < multiplier k M * m % p ∨ multiplier k M * m % p = 0 := by
  have hm := h.pos
  have hl := hr.active (by omega : 21 ≤ M)
  have hb := h.budget_le hl
  have hc := hx
  have hs : Lists (primes k M) (unit (primes k M) fun _ => multiplier k M)
      (2*cutoff (scale M) M) M (exp ((primes k M).card * saving (scale M) M)) :=
    fun S hu hv => (hc S hu hv).trans (exp_le_exp.mpr hb)
  obtain ⟨m,hm',hu,hit⟩ := finite_hits h.frame hm (h.count.trans hb) (depth_bound hr hlow) (h.power hl)
    (N:=span k M) (Nat.le_ceil _) hs
  refine ⟨m,hm',?_,fun p hp => Or.inl (hit p hp)⟩
  calc
    _ ≤ ((20*k^3:ℕ):ℝ) * span k M := by
      exact_mod_cast hu.trans (Nat.mul_le_mul_right _ h.repeat_bound)
    _ ≤ ((20*k^3:ℕ):ℝ) * (3 * exp (4*(1/(M:ℝ))*k)) := by gcongr; exact h.span_le
    _ = _ := by push_cast; ring

/-- Explicit estimate valid at each k and M. The arithmetic condition is local to k. -/
theorem finite_bound (h : Large k M) (hr : Ready k) (hlow : 32 ≤ M) (hx : Good k M) :
    (least k:ℝ) ≤ 60*(k:ℝ)^5 * exp (8*(k:ℝ)/M) := by
  obtain ⟨m,hm,hu,hit⟩ := find h hr hlow hx
  have hadm : Admissible k (multiplier k M * m) := by
    refine (admissible_iff_residues _ _).mpr
      ⟨h.multiple.trans_le (Nat.le_mul_of_pos_right _ hm), ?_⟩
    intro p hp
    by_cases he : p ∈ primes k M
    · exact (hit p he).symm
    · have hq : p ∣ smallPart k M := dvd_prod_of_mem id (mem_sdiff.mpr ⟨hp, he⟩)
      exact Or.inl (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hq (k ^ 2)) m))
  have hv := upper_part (k:=k) h.pos
  calc
    _ ≤ ((multiplier k M * m:ℕ):ℝ) := by exact_mod_cast least_le hadm
    _ = (k:ℝ)^2 * smallPart k M * m := by simp [multiplier]
    _ ≤ (k:ℝ)^2 * exp (4*(1/(M:ℝ))*k) *
        (60*k^3 * exp (4*(1/(M:ℝ))*k)) := by gcongr
    _ = _ := by
      rw [show 8*(k:ℝ)/M = 4*(1/(M:ℝ))*k + 4*(1/(M:ℝ))*k by ring, exp_add]
      ring

theorem log_bound (h : Large k M) (hr : Ready k) (hlow : 32 ≤ M) (hx : Good k M) :
    log (least k) ≤ log 60 + 5*log k + 8*(k:ℝ)/M := by
  have hk : 0 < k := by have := h.lower; omega
  have hp : 0 < (least k:ℝ) := by exact_mod_cast (show 0 < least k by
    have := two_mul_lt_least k
    omega)
  apply (log_le_log hp (finite_bound h hr hlow hx)).trans
  rw [log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_pow]
  norm_num

/-- Quantitative transfer to the logarithm of the actual minimum. -/
theorem transfer (h : Ready k) (hlow : 32 ≤ M) (hu : (M:ℝ) ≤ 2*log k) (hx : Good k M) :
    log (least k) ≤ 9*(k:ℝ)/M := by
  have hm : 1 ≤ M := by omega
  have he := log_bound (h.large hm hu) h hlow hx
  have hf := h.slack_root.trans (h.mass hm hu)
  have hg : log 60 + 5 * log (k:ℝ) ≤ (k:ℝ)/M := by
    apply le_trans _ hf
    nlinarith [h.one,h.range,log_le_self (show (0:ℝ) ≤ 60 by norm_num)]
  rw [mul_div_assoc] at he ⊢
  linarith

end Erdos451.Rates.Weighted
