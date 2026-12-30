module

public import Rates451.Bill

@[expose] public section

/-!
# Repeated interval averaging for short simultaneous hits

The contribution of a frequency away from zero is raised to a high power
by adding independent summands. The support grows linearly with the number
of summands.
-/

noncomputable section

namespace Erdos451.Rates.Weighted

open Finset Real Fourier

variable {A k N R : ℕ} {s : Finset ℕ} {a : ℕ → ℕ}

/-- The Fourier expansion for the sum of R positive summands with a fixed shift. -/
def mean (k N R t : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) : ℂ :=
  ∑ h ∈ words s, phase (t*freq s a h) * packet N (freq s a h)^R * mass k s h

lemma sum_step (k N R t : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) :
    mean k N (R+1) t s a = ∑ i ∈ range N, mean k N R (t+(i+1)) s a := by
  unfold mean
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [pow_succ,← mul_assoc,show packet N (freq s a h) =
    ∑ i ∈ range N, phase ((i+1:ℕ)*freq s a h) from rfl]
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_add t,add_mul,phase_add]
  ring

lemma mean_zero {t : ℕ}
    (h : ∀ m : ℕ, t+R ≤ m → m ≤ t+R*N → trial k s a m = 0) :
    mean k N R t s a = 0 := by
  induction R generalizing t with
  | zero =>
    simpa only [mean,pow_zero,mul_one,trial_expansion] using h t (by simp) (by simp)
  | succ R ih =>
    rw [sum_step]
    apply sum_eq_zero
    intro i hi
    have hl := mem_range.mp hi
    apply ih
    intro m hm hm'
    exact h m (by omega) (by rw [Nat.succ_mul]; omega)

/-- The part away from zero is damped by a factor of at least two per summand. -/
lemma decay (r : Frame A k s a) {η : ℝ} (hn : 2*(modulus s:ℝ)^η ≤ N)
    (R : ℕ) {U : Finset (s → ℤ)} (hw : U ⊆ words s)
    (hf : ∀ h ∈ U, ¬ Near s a η h) :
    ∑ h ∈ U, ‖packet N (freq s a h)^R * mass k s h‖ ≤
      ((N:ℝ)/2)^R * (totalCost A 0)^s.card := by
  calc
    _ ≤ ∑ h ∈ U, ((N:ℝ)/2)^R * ‖mass k s h‖ := by
      apply sum_le_sum
      intro h hh
      rw [norm_mul,norm_pow]
      have hp : ‖packet N (freq s a h)‖ ≤ (N:ℝ)/2 := by
        apply (packet_far N (lt_of_not_ge (hf h hh))).trans
        linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp R) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (amp_total r hw) (by positivity)

/-- A small absolute sum over the nonconstant near frequencies suffices. -/
theorem short_hits (r : Frame A k s a) {η : ℝ} (hn : 2*(modulus s:ℝ)^η ≤ N)
    (hr : 1 ≤ R) (hp : 4*(totalCost A 0)^s.card ≤ (2:ℝ)^R)
    (hc : ∀ U ⊆ words s, (∀ h ∈ U, h ≠ 0) → (∀ h ∈ U, Near s a η h) →
      ∑ h ∈ U, ‖mass k s h‖ ≤ 1/2) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ R*N ∧ ∀ p ∈ s, k < a p * m % p := by
  classical
  have hN : 0 < (N:ℝ) := by
    have hP : 0 < (modulus s:ℝ) := by exact_mod_cast r.mod_pos
    exact lt_of_lt_of_le (by positivity) hn
  let W := (words s).erase 0
  let f (h : s → ℤ) := ‖packet N (freq s a h)^R * mass k s h‖
  have upper : ‖mean k N R 0 s a - (N:ℂ)^R‖ ≤ (N:ℝ)^R/2 + (N:ℝ)^R/4 := by
    simp only [mean,Nat.cast_zero,zero_mul,phase_zero,one_mul]
    rw [← sum_erase_add _ _ r.zero_mem,freq_zero,packet_zero,zero_mass r,mul_one,
      add_sub_cancel_right]
    apply (norm_sum_le _ _).trans
    rw [← sum_filter_add_sum_filter_not W (Near s a η) f]
    apply add_le_add
    · let U := W.filter (Near s a η)
      have hu := hc U (fun _ hh => (mem_erase.mp (mem_filter.mp hh).1).2)
        (fun _ hh => (mem_erase.mp (mem_filter.mp hh).1).1) (fun _ hh => (mem_filter.mp hh).2)
      calc
        _ ≤ ∑ h ∈ U, (N:ℝ)^R * ‖mass k s h‖ := by
          apply sum_le_sum
          intro h _
          dsimp only [f]
          rw [norm_mul,norm_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (packet_le N _) R) (norm_nonneg _)
        _ ≤ _ := by
          rw [← mul_sum]
          linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (N:ℝ)^R)]
    · apply (decay r hn R (U:=W.filter (fun h => ¬ Near s a η h))
        (fun _ hh => (mem_erase.mp (mem_filter.mp hh).1).2)
        (fun _ hh => (mem_filter.mp hh).2)).trans
      rw [div_pow,div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^R)).mpr
      linarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (N:ℝ)^R)]
  by_contra! h
  have hz : mean k N R 0 s a = 0 := by
    apply mean_zero
    intro m hm hm'
    by_contra htt
    obtain ⟨p,hp',hle⟩ := h m (by omega) (by omega)
    exact hle.not_gt (hit r htt p hp')
  rw [hz,zero_sub,norm_neg,norm_pow,Complex.norm_natCast] at upper
  linarith [pow_pos hN R]

end Erdos451.Rates.Weighted
