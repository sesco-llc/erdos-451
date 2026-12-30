module

public import Rates451.Profiles
public import Rates451.Gap
public import Rates451.VariableMean

@[expose] public section

/-!
# One finite counting question with a total label budget
-/

noncomputable section
namespace Erdos451.Rates.Weighted
open Finset Real Fourier

variable {A k T M N : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {η C : ℝ}
variable {U : Finset (s → ℤ)}

/-- Bound only the sets of integers for the given choice of residues. -/
def Lists (s : Finset ℕ) (c : ℕ → ℕ) (B M : ℕ) (C : ℝ) : Prop :=
  ∀ S : Finset ℤ,
    (∀ z ∈ S, |(z : ℝ)| ≤ (modulus s:ℝ) ^ (1 - 1/(2*(M:ℝ)))) →
    (∀ z ∈ S, Profile s c B z) →
    (S.card:ℝ) ≤ C

def ClassLimit (s : Finset ℕ) (a : ℕ → ℕ) (T : ℕ) (η C : ℝ) : Prop :=
  ∀ (U : Finset (s → ℤ)) (b : s → ℤ), U ⊆ words s → (∀ h ∈ U, Short s h) →
    (∀ h ∈ U, Near s a η h) → (∀ h ∈ U, bucket T h = b) → (U.card:ℝ) ≤ C

lemma classes (r : Frame A k s a)
    (ht : 2 ≤ (modulus s:ℝ)^((1/(M:ℝ))/2))
    (hx : Lists s (unit s a) (2*T) M C) : ClassLimit s a T (1/M) C := by
  intro U b hw hs hn hb
  rcases U.eq_empty_or_nonempty with h0|⟨g,hg⟩
  · simpa only [h0,card_empty] using (hx ∅ (by simp) (by simp))
  let f (h : s → ℤ) := lift s a h - lift s a g
  have hi : Set.InjOn f ↑U := by
    intro h hh h' hh' heq
    exact r.lift_injective (hw hh) (hw hh') (sub_left_inj.mp heq)
  rw [← card_image_of_injOn hi]
  apply hx (U.image f)
  · intro z hz
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
    have hd := r.diff_small ht (hn h hh) (hn g hg)
    rwa [show (1/(M:ℝ))/2 = 1/(2*(M:ℝ)) by ring] at hd
  · intro z hz
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
    exact profile r (hs h hh) (hs g hg) ((hb h hh).trans (hb g hg).symm)

lemma one_bucket (r : Frame A k s a) (he : 0 < η)
    (hc : ClassLimit s a T η C) (hw : U ⊆ words s) (hs : ∀ h ∈ U, Short s h)
    (hn : ∀ h ∈ U, h ≠ 0) (hu : ∀ h ∈ U, Near s a η h) (b : s → ℤ)
    (hb : ∀ h ∈ U, bucket T h = b) :
    ∑ h ∈ U, ‖mass k s h‖ ≤ C*(base A η)^s.card * bill k s b := by
  have hC : (U.card:ℝ) ≤ C := hc U b hw hs hu hb
  have hp := nonneg r b
  have hb' := base_pos r.pos η
  calc
    _ ≤ ∑ _h ∈ U, (base A η)^s.card * bill k s b := by
      apply sum_le_sum
      intro h hh
      have h1 := amp_near r he (hw hh) (hn h hh) (hu h hh) T
      rwa [hb h hh] at h1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      gcongr

lemma close_total (r : Frame A k s a) (he : 0 < η)
    (hc : ClassLimit s a T η C) (hw : U ⊆ words s) (hs : ∀ h ∈ U, Short s h)
    (hn : ∀ h ∈ U, h ≠ 0) (hu : ∀ h ∈ U, Near s a η h) :
    ∑ h ∈ U, ‖mass k s h‖ ≤ C*(base A η * totalCost A T)^s.card := by
  have hC : 0 ≤ C := by
    simpa using hc ∅ 0 (by simp) (by simp) (by simp) (by simp)
  have hmap : ∀ h ∈ U, bucket T h ∈ buckets T s := fun _ hh => bucket_mem T (hw hh)
  rw [← sum_fiberwise_of_maps_to hmap]
  apply le_trans (b := ∑ b ∈ buckets T s, C*(base A η)^s.card * bill k s b)
  · apply sum_le_sum
    intro b _
    apply one_bucket r he hc
    · exact fun h hh => hw (mem_filter.mp hh).1
    · exact fun h hh => hs h (mem_filter.mp hh).1
    · exact fun h hh => hn h (mem_filter.mp hh).1
    · exact fun h hh => hu h (mem_filter.mp hh).1
    · exact fun _ hh => (mem_filter.mp hh).2
  · rw [← mul_sum,mul_pow,← mul_assoc]
    have hb := base_pos r.pos η
    exact mul_le_mul_of_nonneg_left (price_sum r T) (by positivity)

theorem finite_hits (r : Frame A k s a) (hm : 1 ≤ M)
    (hd : 4 ≤ s.card*saving A M)
    (hc : ∑ p ∈ s, depth k p ≤ 17*s.card)
    (ht : 2 ≤ (modulus s:ℝ)^((1/(M:ℝ))/2))
    (hn : 2*(modulus s:ℝ)^(1/(M:ℝ)) ≤ N)
    (hx : Lists s (unit s a) (2*cutoff A M) M (exp (s.card*saving A M))) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ repetitions A s.card * N ∧ ∀ p ∈ s, k < a p * m % p := by
  classical
  have hp : 1 ≤ (s.card:ℝ) := by
    suffices 1 ≤ s.card by exact_mod_cast this
    by_contra! hf
    rw [show s.card = 0 by omega,Nat.cast_zero,zero_mul] at hd
    norm_num at hd
  apply short_hits r hn (repetitions_pos _ _) (sufficient_power _)
  intro U hw hn' hu
  rw [← sum_filter_add_sum_filter_not U (Short s)]
  refine le_trans (add_le_add ?_ ?_) (show (1:ℝ)/4+1/4 ≤ 1/2 by norm_num)
  · refine (close_total r (by positivity) (classes r ht hx) ?_ ?_ ?_ ?_).trans
      (amplification r.pos hm le_rfl hd)
    · exact fun _ hh => hw (mem_filter.mp hh).1
    · exact fun _ hh => (mem_filter.mp hh).2
    · exact fun _ hh => hn' _ (mem_filter.mp hh).1
    · exact fun _ hh => hu _ (mem_filter.mp hh).1
  · exact discard r hc hp (fun _ hh => hw (mem_filter.mp hh).1)
      (fun _ hh => (mem_filter.mp hh).2)

end Erdos451.Rates.Weighted
