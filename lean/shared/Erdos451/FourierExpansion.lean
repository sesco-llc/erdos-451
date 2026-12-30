module

public import Erdos451.FourierClasses

@[expose] public section

/-!
# Consecutive averages of the phases
-/

noncomputable section

namespace Erdos451.Fourier

open Finset Real
open scoped ComplexConjugate

section

def packet (N : ℕ) (x : ℝ) : ℂ :=
  ∑ i ∈ range N, phase ((i+1:ℕ)*x)

theorem packet_wave (N : ℕ) (x : ℝ) : packet N x = wave N x * phase x := by
  simp only [packet,wave,sum_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul,phase_add]

theorem packet_zero (N : ℕ) : packet N 0 = N := by simp [packet,phase_zero]

theorem packet_norm (N : ℕ) (x : ℝ) : ‖packet N x‖ = ‖wave N (center x)‖ := by
  have he (i : ℕ) : phase (i*center x) = phase (i*x) := by
    rw [phase_nat_mul,phase_nat_mul,phase_center]
  rw [packet_wave,norm_mul,phase_norm,mul_one]
  simp only [wave,he]

theorem packet_le (N : ℕ) (x : ℝ) : ‖packet N x‖ ≤ N := by
  rw [packet_norm]
  exact wave_unit N _

theorem packet_far (N : ℕ) {x B : ℝ} (h : 1 < |center x| * B) :
    ‖packet N x‖ ≤ B := by
  have hp : 0 < |center x| := by
    by_contra! hn
    rw [le_antisymm hn (abs_nonneg _),zero_mul] at h
    norm_num at h
  rw [packet_norm]
  apply le_of_mul_le_mul_right _ hp
  linarith [wave_power N (center_abs x),mul_nonneg (norm_nonneg (wave N (center x))) hp.le]

theorem phase_sum {ι : Type*} (U : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ U, f i) = ∏ i ∈ U, phase (f i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i U hi ih => rw [sum_insert hi,prod_insert hi,phase_add,ih]

end

/-!
## Expansion of the simultaneous test
-/

section

def test (A k : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) : ℂ :=
  ∏ p : s, localSum A k p.val (a p.val * m)

def term (A k N : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) (h : s → ℤ) : ℂ :=
  packet N (freq s a h) * amplitude A k s h

theorem test_expansion (A k : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) :
    test A k s a m =
    ∑ h ∈ words s, phase (m*freq s a h) * amplitude A k s h := by
  let f (p : s) (h : ℤ) :=
    phase (((a p.val*m:ℕ):ℝ)*h/p.val) * weight A k p.val h
  have he := prod_univ_sum (fun p : s => labels p.val) f
  change (∏ p : s, ∑ i ∈ labels p.val, f p i) = _
  rw [he]
  apply sum_congr rfl
  intro h _
  rw [freq,mul_sum,phase_sum,amplitude,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  dsimp [f]
  congr 2
  rw [Nat.cast_mul]
  ring

theorem expansion (A k N : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) :
    ∑ i ∈ range N, test A k s a (i+1) =
      ∑ h ∈ words s, term A k N s a h := by
  simp only [test_expansion,term,packet,sum_mul]
  rw [sum_comm]

variable {A k : ℕ} {s : Finset ℕ} {a : ℕ → ℕ}

theorem Frame.term_zero (r : Frame A k s a) (N : ℕ) :
    term A k N s a 0 = N := by rw [term,freq_zero,packet_zero,r.amp_zero,mul_one]

theorem Frame.hit {m : ℕ} (r : Frame A k s a) (ht : test A k s a m ≠ 0) :
    ∀ p ∈ s, k < a p * m % p := by
  intro p hp
  by_contra! he
  apply ht
  exact prod_eq_zero (mem_univ (⟨p,hp⟩:s)) ((r.room p hp).local_vanish he)

end

/-!
## Uniform estimates for the nonconstant Fourier words
-/

section

variable {A k N T C : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {η : ℝ} {U : Finset (s → ℤ)}

theorem Frame.far_total (r : Frame A k s a) (N : ℕ) (hw : U ⊆ words s)
    (hf : ∀ h ∈ U, ¬ Near s a η h) :
    ∑ h ∈ U, ‖term A k N s a h‖ ≤ (modulus s:ℝ)^η * (total A 0)^s.card := by
  calc
    _ ≤ ∑ h ∈ U, (modulus s:ℝ)^η * ‖amplitude A k s h‖ := by
      apply sum_le_sum
      intro h hh
      rw [term,norm_mul]
      exact mul_le_mul_of_nonneg_right (packet_far N (lt_of_not_ge (hf h hh))) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (r.amp_total hw) (by positivity)

theorem Frame.near_total (r : Frame A k s a) (N : ℕ) (he : 0 < η)
    (hc : BoundedClasses T C η) (ht : 2 ≤ (modulus s:ℝ)^(η/2)) (hw : U ⊆ words s)
    (hn : ∀ h ∈ U, h ≠ 0) (hu : ∀ h ∈ U, Near s a η h) :
    ∑ h ∈ U, ‖term A k N s a h‖ ≤
      (N:ℝ)*((C:ℝ)*(base A η * total A T)^s.card) := by
  calc
    _ ≤ ∑ h ∈ U, (N:ℝ) * ‖amplitude A k s h‖ := by
      apply sum_le_sum
      intro h _
      rw [term,norm_mul]
      exact mul_le_mul_of_nonneg_right (packet_le N _) (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (r.close_total he hc ht hw hn hu) (by positivity)

theorem Frame.error (r : Frame A k s a) (N : ℕ) (he : 0 < η)
    (hc : BoundedClasses T C η) (ht : 2 ≤ (modulus s:ℝ)^(η/2)) :
    ‖(∑ i ∈ range N, test A k s a (i+1)) - N‖ ≤
      (N:ℝ)*((C:ℝ)*(base A η * total A T)^s.card) +
        (modulus s:ℝ)^η * (total A 0)^s.card := by
  classical
  let W := (words s).erase 0
  let f (h : s → ℤ) := ‖term A k N s a h‖
  rw [expansion,← sum_erase_add _ _ r.zero_mem,r.term_zero,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  rw [← sum_filter_add_sum_filter_not W (Near s a η) f]
  apply add_le_add
  · apply r.near_total N he hc ht
    · exact fun _ hh => (mem_erase.mp (mem_filter.mp hh).1).2
    · exact fun _ hh => (mem_erase.mp (mem_filter.mp hh).1).1
    · exact fun _ hh => (mem_filter.mp hh).2
  · apply r.far_total
    · exact fun _ hh => (mem_erase.mp (mem_filter.mp hh).1).2
    · exact fun _ hh => (mem_filter.mp hh).2

end

end Erdos451.Fourier
