module

public import Rates451.Setup

@[expose] public section

/-!
# A square root moment for a single Fourier label
-/

noncomputable section
namespace Erdos451.Rates.Weighted
open Finset Real Fourier

def momentTerm (x : ℝ) : ℝ := √(1+x) / x^2

lemma telescope {x : ℝ} (hx : 1 ≤ x) :
    momentTerm x ≤ 8 * (1/√x - 1/√(x+1)) := by
  have hp : 0 < x := by linarith
  have hq : √(x+1) ≤ 2*√x :=
    (sqrt_le_left (by positivity)).mpr (by rw [mul_pow,sq_sqrt hp.le]; linarith)
  have hi : (√(x+1) + √x) * (√(x+1) - √x) = 1 := by
    rw [← sq_sub_sq,sq_sqrt hp.le,sq_sqrt (by positivity)]
    ring
  have hr : 1/√x - 1/√(x+1) = 1 / (√x * √(x+1) * (√(x+1) + √x)) := by
    field_simp
    linarith only [hi]
  rw [hr,momentTerm,add_comm 1, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (x+1)*√x*(√(x+1)+√x) := by
      conv_rhs => lhs; lhs; rw [← sq_sqrt (by positivity : 0 ≤ x+1)]
      ring
    _ ≤ (2*x)*√x*(2*√x+√x) := by gcongr; linarith
    _ = 6*x^2 := by
      have := congrArg (fun t => 6*x*t) (sq_sqrt hp.le)
      linarith
    _ ≤ _ := by nlinarith

lemma moment_range (p : ℕ) : (∑ i ∈ range p, momentTerm ((i:ℝ)+1)) ≤ 8 := by
  let f (i : ℕ) := 8*(1/√((i:ℝ)+1))
  calc
    _ ≤ ∑ i ∈ range p, (f i - f (i+1)) := by
      apply sum_le_sum
      intro i _
      dsimp [f]
      rw [Nat.cast_succ,← mul_sub]
      exact telescope (by simp)
    _ ≤ _ := by
      rw [sum_range_sub']
      apply (sub_le_self _ (by dsimp [f]; positivity)).trans
      simp [f]

lemma moment_nonneg (x : ℝ) : 0 ≤ momentTerm x := by unfold momentTerm; positivity

lemma moment_tail (p : ℕ) :
    (∑ h ∈ tail p 0, momentTerm (h.natAbs:ℝ)) ≤ 16 := by
  let f (h : ℤ) : ℝ := momentTerm (h.natAbs:ℝ)
  let S := (range p).image (fun i : ℕ => ((0+i+1:ℕ):ℤ))
  let U := (range p).image (fun i : ℕ => -((0+i+1:ℕ):ℤ))
  have hs : ∑ h ∈ S, f h ≤ 8 := by
    unfold S
    apply (sum_image_le_of_nonneg (by intros; apply moment_nonneg)).trans
    simp only [f,Int.natAbs_natCast]
    simpa only [Nat.zero_add, Nat.cast_add, Nat.cast_one] using moment_range p
  have hu : ∑ h ∈ U, f h ≤ 8 := by
    unfold U
    apply (sum_image_le_of_nonneg (by intros; apply moment_nonneg)).trans
    simp only [f,Int.natAbs_neg,Int.natAbs_natCast]
    simpa only [Nat.zero_add, Nat.cast_add, Nat.cast_one] using moment_range p
  change ∑ h ∈ tail p 0, f h ≤ _
  apply (sum_le_sum_of_subset_of_nonneg (tail_subset 0 p)
    (by intros; apply moment_nonneg)).trans
  have hi : 0 ≤ ∑ h ∈ S ∩ U, f h := sum_nonneg fun _ _ => moment_nonneg _
  have he := sum_union_inter (s₁:=S) (s₂:=U) (f:=f)
  change ∑ h ∈ S ∪ U, f h ≤ _
  linarith

lemma moment_local {k p A : ℕ} (r : Room A k p) :
    (∑ h ∈ labels p, ‖weight A k p h‖ * √(1+(h.natAbs:ℝ))) ≤ 17*A^2 := by
  have he : labels p ⊆ insert 0 (tail p 0) := by
    intro h hh
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun hn =>
      mem_filter.mpr ⟨hh,Int.natAbs_pos.mpr hn⟩)
  have hz : (0:ℤ) ∉ tail p 0 := by simp [tail]
  apply (sum_le_sum_of_subset_of_nonneg he (by intros; positivity)).trans
  rw [sum_insert hz,r.constant,norm_one,Int.natAbs_zero,Nat.cast_zero,add_zero,
    sqrt_one,one_mul]
  have hu : (1:ℝ) ≤ A := by exact_mod_cast r.pos
  calc
    _ ≤ 1 + ∑ h ∈ tail p 0, (A:ℝ)^2 * momentTerm (h.natAbs:ℝ) := by
      apply add_le_add_right
      apply sum_le_sum
      intro h hh
      obtain ⟨hl,ht⟩ := mem_filter.mp hh
      exact (mul_le_mul_of_nonneg_right (r.power hl (Int.natAbs_pos.mp ht))
        (sqrt_nonneg _)).trans_eq (by unfold momentTerm; ring)
    _ ≤ _ := by
      rw [← mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left (moment_tail p) (sq_nonneg (A:ℝ))]

end Erdos451.Rates.Weighted
