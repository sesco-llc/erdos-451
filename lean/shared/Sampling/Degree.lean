module

public import Sampling.Cells
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Substitution
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.FrameSubstitution
import OAI.NumberTheory.ABC.Witt.Bounds
import OAI.NumberTheory.ABC.Witt.WeightsSupport

/-!
# Restricting the cost outside the shared row

The input and its pullback have the same total weight bound. The sharing map
can increase the bound only through the row supplying the divisor.
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Sampling

open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial Real

variable {α K : Type} [Fintype α] [DecidableEq α] [Field K] {p m R : ℕ}

def off (i a : α) : ℝ := if a = i then 0 else 1

def cap (m R r : ℕ) : ℝ := (r : ℝ) * (ceilOdd m + 33) * R

lemma cap_nonneg (m R r : ℕ) : 0 ≤ cap m R r := by unfold cap; positivity

lemma odd_bounds (m : ℕ) : oddH m ≤ ceilOdd m ∧ (ceilOdd m:ℝ) ≤ oddH m + 1 := by
  have h : 0 ≤ oddH m := by unfold oddH; positivity
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one h).le⟩

omit [DecidableEq α] in
lemma input_degree {e : Exps α (m+1)} (he : regular p R (32 * (Fintype.card α)) (above e))
    (hb : ∀ i, e (i,0) < R) :
    Finsupp.weight (wt p) e ≤ cap m R (Fintype.card α) := by
  have hc : center m R ≤ ceilOdd m * (R:ℝ) :=
    mul_le_mul_of_nonneg_right (odd_bounds m).1 (by positivity)
  rw [wt_above]
  calc
    _ ≤ ∑ i : α, ((R:ℝ) + center m R + |rowWt p i (above e) - center m R|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h : (e (i,0):ℝ) < R := by exact_mod_cast hb i
      linarith only [h, le_abs_self (rowWt p i (above e) - center m R)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change _ + dev p (center m R) (above e) ≤ _
      unfold cap
      unfold regular at he
      nlinarith only [he,mul_le_mul_of_nonneg_left hc
        (Nat.cast_nonneg (α:=ℝ) (Fintype.card α))]

lemma off_limit (i : α) {e : Exps α (m+1)}
    (he : Finsupp.weight (scaledWt p (off i)) e ≤ cap m R (Fintype.card α))
    {B : ℕ} (u : α → Fin B) (hu : ∀ a, (u a).val = e (a,0)) :
    baseOutside i u ≤ (34 * (Fintype.card α:ℝ) + ceilOdd m) * R +
        dev p (center m R) (above e) := by
  have h : baseOutside i u + (Fintype.card α:ℝ) * center m R ≤
      Finsupp.weight (scaledWt p (off i)) e +
        dev p (center m R) (above e) + center m R := by
    rw [baseOutside, scaledWt_above, dev]
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    conv_rhs =>
      arg 2
      rw [← show (∑ a : α, if a = i then center m R else 0) = center m R by simp]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a = i
    · simp only [off, ha, ite_true, zero_mul]
      linarith [abs_nonneg (rowWt p i (above e) - center m R)]
    · simp only [off, ha, ite_false, one_mul, hu]
      linarith only [neg_le_abs (rowWt p a (above e) - center m R)]
  have h₁ : center m R ≤ ceilOdd m * (R:ℝ) :=
    mul_le_mul_of_nonneg_right (odd_bounds m).1 (by positivity)
  have h₂ : ceilOdd m * (R:ℝ) ≤ center m R + R := by
    unfold center
    linarith only [mul_le_mul_of_nonneg_right (odd_bounds m).2 (Nat.cast_nonneg (α:=ℝ) R)]
  unfold cap at he
  linarith only [h,he,h₁,mul_le_mul_of_nonneg_left h₂
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card α))]

omit [Fintype α] in
lemma off_degree (i : α) {d : ℝ} {f : WP α (m+1) K} (h : Deg (wt p) d f) :
    Deg (scaledWt p (off i)) d f := by
  intro e he
  apply le_trans _ (h e he)
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_of_le_one_left (wt_nonneg p _) (by unfold off; split <;> norm_num)

variable [Fact p.Prime]

omit [Fintype α] in
lemma share_off (i : α) (r : α → ℕ) {d : ℝ} {f : WP α (m+1) K}
    (h : Deg (wt p) d f) :
    Deg (scaledWt p (off i)) d (share p i r f) := by
  refine h.waeval_wt fun j => ?_
  rw [← zero_add (1:ℝ)]
  refine WDeg.mul ?_ ?_
  · have hx := (WDeg.wx_scaled (v:=off i) (R:=K) (s:=m+1) (p:=p) (i:=i)).pow (r j)
    simpa [off] using hx
  · split
    · exact WDeg.one.mono zero_le_one
    · rename_i hn
      have hx := WDeg.wx_scaled (v:=off i) (R:=K) (s:=m+1) (p:=p) (i:=j)
      simpa [off, hn] using hx

def testFrame (M : Matrix α α (W p (m+1) K)) (i j : α) (b : Bool) :
    WP α (m+1) K →ₐ[K] WP α (m+1) K :=
  if b then (share p i (fun a => if a = j then 0 else 1)).comp (pull M) else pull M

lemma test_degree [CharP K p] (M : Matrix α α (W p (m+1) K)) (i j : α)
    (b : Bool) {d : ℝ} (hd : 0 ≤ d) {f : WP α (m+1) K} (h : Deg (wt p) d f) :
    Deg (wt p) (2 * d) (testFrame M i j b f) ∧
    Deg (scaledWt p (off i)) d (testFrame M i j b f) := by
  have hM := deg_pull M h
  unfold testFrame
  split
  · rw [AlgHom.comp_apply]
    refine ⟨?_,share_off _ _ hM⟩
    have hz : ∀ a : α, (if a = j then 0 else 1 : ℕ) ≤ 1 := by intro a; split <;> simp
    simpa only [Nat.cast_one,one_add_one_eq_two] using wt_share i hz hM
  · exact ⟨hM.mono (by linarith),off_degree i hM⟩

lemma test_energy [CharP K p] (M : Matrix α α (W p (m+1) K)) (i j : α)
    (b : Bool) {d : ℝ} {f : WP α (m+1) K} (h : Deg (en p) d f) :
    Deg (en p) d (testFrame M i j b f) := by
  unfold testFrame
  split
  · rw [AlgHom.comp_apply]
    exact en_share _ _ (en_pull M h)
  · exact en_pull M h

end Erdos451.Rates.Sampling

