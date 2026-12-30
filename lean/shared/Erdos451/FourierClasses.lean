module

public import Erdos451.FourierWords

@[expose] public section

/-!
# The bounded-cluster estimate applies to differences within each class
-/

noncomputable section

namespace Erdos451.Fourier

open Finset Real
open scoped ComplexConjugate

section

def bucket {s : Finset ℕ} (T : ℕ) (h : s → ℤ) : s → ℤ :=
  fun p => retain T (h p)

def BoundedClasses (T C : ℕ) (η : ℝ) : Prop :=
  ∀ {A k : ℕ} {s : Finset ℕ} {a : ℕ → ℕ}, Frame A k s a →
    2 ≤ (modulus s:ℝ)^(η/2) →
    ∀ (U : Finset (s → ℤ)) (b : s → ℤ), U ⊆ words s →
      (∀ h ∈ U, Near s a η h) → (∀ h ∈ U, bucket T h = b) → U.card ≤ C

variable {A k T : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {h g : s → ℤ} {η : ℝ}

theorem Frame.lift_small (r : Frame A k s a) (hh : Near s a η h) :
    |(lift s a h:ℝ)| * (modulus s:ℝ)^η ≤ modulus s := by
  rw [r.lift_real,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (modulus s:ℝ)),mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hh

theorem Frame.diff_small (r : Frame A k s a)
    (ht : 2 ≤ (modulus s:ℝ)^(η/2)) (hh : Near s a η h) (hg : Near s a η g) :
    |((lift s a h - lift s a g:ℤ):ℝ)| ≤ (modulus s:ℝ)^(1-η/2) := by
  have hp : 0 < (modulus s:ℝ) := by exact_mod_cast r.mod_pos
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp η)
  rw [Int.cast_sub,← Real.rpow_add hp,show 1-η/2+η=1+η/2 by ring,
    Real.rpow_add hp,Real.rpow_one]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans
  rw [add_mul]
  linarith [r.lift_small hh,r.lift_small hg,mul_le_mul_of_nonneg_left ht hp.le]

theorem bounded_classes (hc : ClusterBound) (T : ℕ) (he : 0 < η) (hu : η < 1) :
    ∃ C : ℕ, BoundedClasses T C η := by
  obtain ⟨C,hC⟩ := hc (2*T) (η/2) (by positivity) (by linarith)
  refine ⟨C,?_⟩
  intro A k s a r ht U b hw hn hb
  rcases U.eq_empty_or_nonempty with h0|⟨g,hg⟩
  · simp [h0]
  let f (h : s → ℤ) := lift s a h - lift s a g
  have hi : Set.InjOn f ↑U := by
    intro h hh h' hh' heq
    exact r.lift_injective (hw hh) (hw hh') (sub_left_inj.mp heq)
  rw [← card_image_of_injOn hi]
  apply hC s (unit s a) (U.image f) (fun _ hp => r.prime hp) (fun _ hp => r.unit_good hp)
  · intro z hz
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
    exact r.diff_small ht (hn h hh) (hn g hg)
  · intro z hz p hp
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
    let q : s := ⟨p,hp⟩
    have eq : retain T (h q) = retain T (g q) :=
      congrFun ((hb h hh).trans (hb g hg).symm) q
    exact ⟨h q - g q,retain_diff eq,lift_mod_sub a h g q⟩

end

/-!
## Tensor products of coefficient estimates
-/

section

def amplitude (A k : ℕ) (s : Finset ℕ) (h : s → ℤ) : ℂ :=
  ∏ p : s, weight A k p.val (h p)

def price (A k : ℕ) (s : Finset ℕ) (b : s → ℤ) : ℝ :=
  ∏ p : s, cost A k p.val (b p)

def buckets (T : ℕ) (s : Finset ℕ) : Finset (s → ℤ) :=
  Fintype.piFinset fun p : s => large p.val T

variable {A k T : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {η : ℝ} {h : s → ℤ}

theorem bucket_mem (T : ℕ) (hh : h ∈ words s) : bucket T h ∈ buckets T s :=
  Fintype.mem_piFinset.mpr fun p => retain_mem T (mem_words hh p)

theorem price_nonneg (ha : 1 ≤ A) (k : ℕ) (s : Finset ℕ) (b : s → ℤ) :
    0 ≤ price A k s b := prod_nonneg fun _ _ => cost_nonneg ha _ _ _

theorem Frame.price_sum (r : Frame A k s a) (T : ℕ) :
    ∑ b ∈ buckets T s, price A k s b ≤ (total A T)^s.card := by
  have he := prod_univ_sum (fun p : s => large p.val T) (fun p h => cost A k p.val h)
  have hd : ∏ _p : s, total A T = (total A T)^s.card := by simp
  unfold buckets price
  rw [← he,← hd]
  apply prod_le_prod₀
  · exact fun _ _ => sum_nonneg fun _ _ => cost_nonneg r.pos _ _ _
  · exact fun p _ => (r.room p.val p.property).local_mass T

theorem Frame.amp_product (r : Frame A k s a) (hh : h ∈ words s) (T : ℕ) :
    ‖amplitude A k s h‖ ≤ (rho A)^(support s h).card * price A k s (bucket T h) := by
  have he : (∏ p : s, if h p = 0 then 1 else rho A) = (rho A)^(support s h).card := by
    rw [prod_ite,prod_const,prod_const,one_pow,one_mul]
    rfl
  rw [amplitude,norm_prod,← he,price,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun p _ => (r.room p.val p.property).label_cost (mem_words hh p) T)

theorem Frame.amp_near (r : Frame A k s a) (he : 0 < η)
    (hh : h ∈ words s) (hn : h ≠ 0) (hc : Near s a η h) (T : ℕ) :
    ‖amplitude A k s h‖ ≤ (base A η)^s.card * price A k s (bucket T h) :=
  (r.amp_product hh T).trans (mul_le_mul_of_nonneg_right (r.saving he hh hn hc)
    (price_nonneg r.pos _ _ _))

theorem Frame.amp_all (r : Frame A k s a) (hh : h ∈ words s) :
    ‖amplitude A k s h‖ ≤ price A k s h := by
  have he : bucket 0 h = h := funext fun p => retain_zero (h p)
  have hb := r.amp_product hh 0
  rw [he] at hb
  exact hb.trans (mul_le_of_le_one_left (price_nonneg r.pos _ _ _)
    (pow_le_one₀ (rho_pos r.pos).le (rho_lt r.pos).le))

theorem Frame.amp_total (r : Frame A k s a) {U : Finset (s → ℤ)} (hw : U ⊆ words s) :
    ∑ h ∈ U, ‖amplitude A k s h‖ ≤ (total A 0)^s.card := by
  apply (sum_le_sum (fun h hh => r.amp_all (hw hh))).trans
  apply le_trans _ (r.price_sum 0)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => price_nonneg r.pos _ _ _)
  intro h hh
  have he : bucket 0 h = h := funext fun p => retain_zero (h p)
  exact he ▸ bucket_mem 0 (hw hh)

theorem Frame.amp_zero (r : Frame A k s a) : amplitude A k s 0 = 1 :=
  prod_eq_one fun p _ => (r.room p.val p.property).constant

end

/-!
## Summing all close frequencies by their large labels
-/

section

variable {A k T C : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {η : ℝ} {U : Finset (s → ℤ)}

theorem Frame.one_bucket (r : Frame A k s a) (he : 0 < η)
    (hc : BoundedClasses T C η) (ht : 2 ≤ (modulus s:ℝ)^(η/2)) (hw : U ⊆ words s)
    (hn : ∀ h ∈ U, h ≠ 0) (hu : ∀ h ∈ U, Near s a η h) (b : s → ℤ)
    (hb : ∀ h ∈ U, bucket T h = b) :
    ∑ h ∈ U, ‖amplitude A k s h‖ ≤ (C:ℝ)*(base A η)^s.card * price A k s b := by
  have hC : (U.card:ℝ) ≤ C := by exact_mod_cast hc r ht U b hw hu hb
  have hp := price_nonneg r.pos k s b
  have hb' := base_pos r.pos η
  calc
    _ ≤ ∑ _h ∈ U, (base A η)^s.card * price A k s b := by
      apply sum_le_sum
      intro h hh
      have h1 := r.amp_near he (hw hh) (hn h hh) (hu h hh) T
      rwa [hb h hh] at h1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      gcongr

theorem Frame.close_total (r : Frame A k s a) (he : 0 < η)
    (hc : BoundedClasses T C η) (ht : 2 ≤ (modulus s:ℝ)^(η/2)) (hw : U ⊆ words s)
    (hn : ∀ h ∈ U, h ≠ 0) (hu : ∀ h ∈ U, Near s a η h) :
    ∑ h ∈ U, ‖amplitude A k s h‖ ≤ (C:ℝ)*(base A η * total A T)^s.card := by
  have hmap : ∀ h ∈ U, bucket T h ∈ buckets T s := fun _ hh => bucket_mem T (hw hh)
  rw [← sum_fiberwise_of_maps_to hmap]
  apply le_trans (b := ∑ b ∈ buckets T s, (C:ℝ)*(base A η)^s.card * price A k s b)
  · apply sum_le_sum
    intro b _
    apply r.one_bucket he hc ht
    · exact fun h hh => hw (mem_filter.mp hh).1
    · exact fun h hh => hn h (mem_filter.mp hh).1
    · exact fun h hh => hu h (mem_filter.mp hh).1
    · exact fun _ hh => (mem_filter.mp hh).2
  · rw [← mul_sum,mul_pow,← mul_assoc]
    have hb := base_pos r.pos η
    exact mul_le_mul_of_nonneg_left (r.price_sum T) (by positivity)

end

end Erdos451.Fourier
