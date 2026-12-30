module

public import Rates451.WeightedPrice
public import Rates451.WeightedTransfer
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The scale available from a weighted arithmetic bound
-/

noncomputable section
namespace Erdos451.Rates.Harmonic
open Real Filter Asymptotics Fourier Ceiling

variable {k M : ℕ}

def expense (M : ℕ) := bill (2*M) (labelBound M) (width (2*M) (labelBound M))

theorem condition (hd : DirectionBound width) (h : Ready k)
    (hm : 32 ≤ M) (hu : (M:ℝ) ≤ 2*log k) (hs : Ceiling.threshold M ≤ k) :
    Weighted.Good k M := by
  have hl := h.active (by omega : 21 ≤ M)
  have hm' : 1 ≤ M := by omega
  have hv : expense M ^ 2 ≤ k := by
    rw [expense,label_formula]
    exact (Ceiling.arithmetic hm').trans hs
  have hx : (expense M:ℝ) ≤ √(k:ℝ) := by
    rw [le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hv
  have hc := hx.trans (h.cost hm' hu)
  have hq := hx.trans (h.mass hm' hu)
  have hb : 1 ≤ labelBound M := by
    rw [label_formula]
    exact Nat.mul_pos (by decide) (pow_pos hm' _)
  intro S hz ha
  let s := width (2*M) (labelBound M)
  have hf : (Price.threshold (2*M) s:ℝ) ≤ k/(M:ℝ) := by
    apply le_trans _ hq
    exact_mod_cast (show Price.threshold (2*M) s ≤ expense M from Nat.le_add_right _ _)
  have he := hd (2*M) (labelBound M) (by omega) hb (primes k M)
    (unit (primes k M) fun _ => multiplier k M) S
    (fun _ hp => (mem_primeWindow.mp (subset k M hp)).2.2)
    (by rw [Nat.cast_mul,Nat.cast_ofNat]; exact hz) ha (hf.trans hl.le)
  have hg : S.card ≤ expense M := he.trans (Nat.le_add_left _ _)
  exact (Nat.cast_le.mpr hg).trans (hc.trans ((le_add_of_nonneg_right zero_le_one).trans
    (add_one_le_exp _)))

theorem transfer (hd : DirectionBound width) (h : Ready k)
    (hm : 32 ≤ M) (hu : (M:ℝ) ≤ 2*log k) (hs : Ceiling.threshold M ≤ k) :
    log (least k) ≤ 9*(k:ℝ)/M :=
  Weighted.transfer h hm hu (condition hd h hm hu hs)

lemma bin_exp (n : ℕ) : (binary n:ℝ) ≤ exp n := by
  rw [binary,Nat.cast_pow,Nat.cast_ofNat,← mul_one (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _

lemma threshold_le {x : ℝ} (hx : 4*10^9 ≤ x) :
    (Ceiling.threshold ⌈x/10^8⌉₊:ℝ) ≤ exp (exp (exp x)) := by
  have hp : 0 < x := by linarith
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ x/10^8)
  apply (bin_exp _).trans
  rw [exp_le_exp]
  apply (bin_exp _).trans
  rw [exp_le_exp]
  apply (bin_exp _).trans
  rw [exp_le_exp,Ceiling.index]
  push_cast
  linarith

end Erdos451.Rates.Harmonic
