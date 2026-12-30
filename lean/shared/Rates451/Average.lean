module

public import Rates451.LocalProduct
public import Rates451.Moment

@[expose] public section

/-!
# An exponential moment at the correct scale

Here d is the number of prime tests. The logarithm of the
total moment costs at most 41 d uniformly in M.
-/

noncomputable section
namespace Erdos451.Rates.Weighted
open Finset Real Fourier

variable {s : Finset ℕ} {k p A M : ℕ} {a : ℕ → ℕ}

def length (u : ℤ) := log (1+(u.natAbs:ℝ))

lemma length_nonneg (u : ℤ) : 0 ≤ length u :=
  log_nonneg (le_add_of_nonneg_right (by positivity))

def size (s : Finset ℕ) (h : s → ℤ) := ∑ p : s, length (h p)

def Short (s : Finset ℕ) (h : s → ℤ) : Prop := size s h ≤ 90*s.card

lemma moment_cost (r : Frame A k s a) (hp : p ∈ s) :
    ∑ j ∈ labels p, ‖weight (shape k p) k p j‖ * √(1+(j.natAbs:ℝ)) ≤
      exp (7 + 2*depth k p) := by
  apply (moment_local (room r hp)).trans
  have hl := (r.bounds p hp).2.1
  have hs := shape_pos hl
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
  have hl₁ : log 17 ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num), show (3:ℝ) = (3:ℕ)*1 by norm_num,exp_nat_mul]
    exact (show (17:ℝ) ≤ (27/10)^3 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  linarith [shape_depth hl]

lemma moment_factor (j : ℤ) : exp (length j / 2) = √(1+(j.natAbs:ℝ)) := by
  have hp : 0 < (1:ℝ)+j.natAbs := by positivity
  rw [length,← log_sqrt hp.le, exp_log (by positivity)]

lemma moment_total (r : Frame A k s a) (hc : ∑ p ∈ s, depth k p ≤ 17*s.card) :
    ∑ h ∈ words s, ‖mass k s h‖ * exp (size s h / 2) ≤ exp (41*s.card) := by
  let f (p : s) (j : ℤ) := ‖weight (shape k p.val) k p.val j‖ * √(1+(j.natAbs:ℝ))
  have he := prod_univ_sum (fun p : s => labels p.val) f
  calc
    _ = ∏ p : s, ∑ j ∈ labels p.val, f p j := by
      rw [he]
      apply sum_congr rfl
      intro h _
      rw [mass,norm_prod,size,Finset.sum_div,Real.exp_sum,← prod_mul_distrib]
      exact prod_congr rfl fun p _ => by rw [moment_factor]
    _ ≤ ∏ p : s, exp (7 + 2*depth k p.val) :=
      prod_le_prod₀ (fun p _ => sum_nonneg (by intros; unfold f; positivity))
        (fun p _ => moment_cost r p.property)
    _ ≤ _ := by
      rw [← Real.exp_sum,exp_le_exp,Finset.sum_add_distrib,Finset.sum_const,
        card_univ,Fintype.card_coe,nsmul_eq_mul,← Finset.mul_sum,
        ← Finset.attach_eq_univ,Finset.sum_attach (f:=depth k)]
      linarith [Nat.cast_nonneg (α:=ℝ) s.card]

lemma discard (r : Frame A k s a) (hc : ∑ p ∈ s, depth k p ≤ 17*s.card)
    (hd : 1 ≤ (s.card:ℝ)) {U : Finset (s → ℤ)}
    (hw : U ⊆ words s) (hl : ∀ h ∈ U, ¬Short s h) :
    ∑ h ∈ U, ‖mass k s h‖ ≤ 1/4 := by
  apply le_of_mul_le_mul_right _ (exp_pos (45*s.card))
  rw [sum_mul]
  calc
    _ ≤ ∑ h ∈ U, ‖mass k s h‖ * exp (size s h / 2) := by
      refine sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)
      have hu := hl h hh
      unfold Short at hu
      linarith
    _ ≤ exp (41*s.card) := (sum_le_sum_of_subset_of_nonneg hw
      (by intros; positivity)).trans (moment_total r hc)
    _ ≤ _ := by
      rw [show 45*(s.card:ℝ) = 4*s.card + 41*s.card by ring,exp_add,← mul_assoc]
      apply le_mul_of_one_le_left (exp_pos _).le
      linarith [add_one_le_exp (4*(s.card:ℝ))]

end Erdos451.Rates.Weighted
