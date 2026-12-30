module

public import Sampling.Count

/-!
# Witt polynomials with direction-dependent tolerances

The passage from regularity to an order estimate follows the shared-factor
test in openai/math, JetCount.InitialPolynomial, with total deviations and
each direction's own tolerance.
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Sampling

open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial Real

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K] {m p R : ℕ}
  {L : ℝ} {f : WP α (m+1) K}

lemma order_before (j : α) (hf : OnSupp (fun e => regular p R L (above e)) f) :
    Low (scaledWt p (off j)) (((Fintype.card α:ℝ)-1) * center m R - L * R) f := by
  intro e he
  have hs : ∑ a : α, (off j a) * center m R =
      ((Fintype.card α:ℝ)-1) * center m R := by
    have key (a : α) : off j a = 1 - (if a = j then 1 else 0) := by
      unfold off
      split <;> simp
    rw [← Finset.sum_mul]
    simp [key, Finset.sum_sub_distrib]
  rw [scaledWt_above, ← hs]
  apply le_trans (sub_le_sub_left (hf e he) _)
  unfold dev
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a = j
  · simp [off,ha]
  · simp only [off,ite_eq_right ha,one_mul]
    linarith only [neg_le_abs (rowWt p a (above e) - center m R),
      Nat.cast_nonneg (α:=ℝ) (e (a,0))]

omit [DecidableEq α] in
lemma order_margin (hn : 2 ≤ Fintype.card α) (hL : 34 * (Fintype.card α:ℝ) + 2 * ceilOdd m ≤ L) :
    cap m R (Fintype.card α) - 3*L*R ≤
      ((Fintype.card α:ℝ) - 1) * center m R - L*R - (center m R + L*R) := by
  have hn' : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left (odd_bounds m).2 (sub_nonneg.mpr hn')
  have hk : (Fintype.card α:ℝ) * (ceilOdd m + 33) - 3 * L ≤
      ((Fintype.card α:ℝ) - 1) * oddH m - L - (oddH m + L) := by
    linarith only [h,hL]
  unfold cap center
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) R)]

lemma order_after [Fact p.Prime] (i j : α) (hn : 2 ≤ Fintype.card α)
    (hL : 34 * (Fintype.card α:ℝ) + 2 * ceilOdd m ≤ L)
    (hf : OnSupp (fun e => regular p R L (above e)) f)
    (hs : OnSupp (fun e => regular p R L (above e))
      (share p i (fun a => if a = j then 0 else 1) f)) :
    Low (baseWt i) (cap m R (Fintype.card α) - 3*L*R)
      (share p i (fun a => if a = j then 0 else 1) f) := by
  let r : α → ℕ := fun a => if a = j then 0 else 1
  have hh : Low (scaledWt p (fun a => (r a:ℝ)))
      (((Fintype.card α:ℝ)-1) * center m R - L * R) f := by
    rw [show (fun a => (r a:ℝ)) = off j by funext a; simp [r,off]]
    exact order_before j hf
  intro e he
  have ho := low_share i hh e he
  simp only [scaledWt_above, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at ho
  have hd : |rowWt p i (above e) - center m R| ≤ L * R := by
    apply le_trans _ (hs e he)
    unfold dev
    exact Finset.single_le_sum (f := fun j => |rowWt p j (above e) - center m R|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  apply le_trans (order_margin hn hL)
  simp [baseWt, Finsupp.weight_apply, Finsupp.sum_fintype]
  linarith only [ho, (abs_le.mp hd).2]

theorem weightedSeed : WeightedSeed := by
  intro α β K _ _ _ _ m p hp hc hm hn M i j _ L hL hw
  let R := (m+1)^3 * p^m
  have hR : 0 < R := Nat.mul_pos (pow_pos (Nat.succ_pos _) _) (pow_pos hp.out.pos _)
  have hs : m^2*p^m ≤ R := by
    unfold R
    gcongr <;> omega
  obtain ⟨g,hg,hdeg,ht⟩ := simultaneous hR hs hn M i j L hw
  refine ⟨g,hg,hdeg,?_⟩
  intro b
  apply order_after (i b) (j b) hn (hL b)
  · simpa [testFrame] using ht b false
  · simpa [testFrame] using ht b true

end Erdos451.Rates.Sampling

