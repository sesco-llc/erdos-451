module

public import Erdos451.FourierExpansion

@[expose] public section

/-!
# Fix all parameters before the prime set is chosen
-/

noncomputable section

namespace Erdos451.Fourier

open Finset Real
open scoped ComplexConjugate

section

open Filter Topology

variable {A T : ℕ} {δ η : ℝ}

theorem width_choice (hd : 0 < δ) : ∃ A : ℕ, 1 ≤ A ∧ 4 ≤ (A:ℝ)*δ := by
  obtain ⟨A,hA⟩ := exists_nat_gt (4/δ)
  have ha : 0 < (A:ℝ) := lt_trans (by positivity) hA
  exact ⟨A,by exact_mod_cast (show 0 < A by exact_mod_cast ha),(div_lt_iff₀ hd).mp hA |>.le⟩

theorem label_choice (ha : 1 ≤ A) (he : 0 < η) :
    ∃ T : ℕ, base A η * total A T < 1 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => total A n) atTop (𝓝 1) := by
    simpa only [total,add_zero] using
      (ht.const_div_atTop (4*(A:ℝ)^2 / rho A)).const_add 1
  have hh : Tendsto (fun n => base A η * total A n) atTop (𝓝 (base A η)) := by
    simpa only [mul_one] using hs.const_mul (base A η)
  exact (hh.eventually (gt_mem_nhds (base_lt ha he))).exists

theorem count_choice (ha : 1 ≤ A) (hT : base A η * total A T < 1) (C : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ d ≥ D, (C:ℝ)*(base A η * total A T)^d ≤ 1/4 := by
  have hp := base_pos ha η
  have ht : 0 < total A T := by linarith [total_one ha T]
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hT).const_mul (C:ℝ)
  rw [mul_zero] at hl
  obtain ⟨d,hd⟩ := (hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))).exists_forall_of_atTop
  exact ⟨d+1, by omega, fun n hn => hd n (by omega)⟩

theorem height_choice (ha : 1 ≤ A) (he : 0 < η) :
    ∃ K : ℕ, 8*A ≤ K ∧ ∀ k ≥ K, 4*total A 0 ≤ (k:ℝ)^(η/2) := by
  have hh : 0 ≤ 4*total A 0 := by linarith [total_one ha 0]
  obtain ⟨n,hn⟩ := exists_nat_gt ((4*total A 0)^((η/2)⁻¹))
  refine ⟨8*A+n,by omega,?_⟩
  intro k hk
  have hnk : (n:ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
  have hp := Real.rpow_le_rpow (by positivity) (hn.le.trans hnk) (by positivity : 0 ≤ η/2)
  rwa [Real.rpow_inv_rpow hh (by positivity)] at hp

/-- Uniform thresholds for a fixed width parameter. -/
structure Thresholds (A K D T C : ℕ) (η : ℝ) : Prop where
  width : 1 ≤ A
  size : 8*A ≤ K
  count : 1 ≤ D
  power : ∀ k ≥ K, 4*total A 0 ≤ (k:ℝ)^(η/2)
  classes : BoundedClasses T C η
  close : ∀ d ≥ D, (C:ℝ)*(base A η * total A T)^d ≤ 1/4

theorem choose (hc : ClusterBound) (ha : 1 ≤ A) (he : 0 < η) (hu : η < 1) :
    ∃ K D T C : ℕ, Thresholds A K D T C η := by
  obtain ⟨T,hT⟩ := label_choice ha he
  obtain ⟨C,hC⟩ := bounded_classes hc T he hu
  obtain ⟨D,hD,hc'⟩ := count_choice ha hT C
  obtain ⟨K,hK,hp⟩ := height_choice ha he
  exact ⟨K,D,T,C,ha,hK,hD,hp,hC,hc'⟩

theorem Thresholds.frame {K D C k : ℕ} {s : Finset ℕ} {a : ℕ → ℕ}
    (u : Thresholds A K D T C η) (hd : 4 ≤ (A:ℝ)*δ) (hk : K ≤ k)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ k < p ∧ p < 2*k ∧ δ*p ≤ (p:ℝ)-k)
    (ha : ∀ p ∈ s, ¬ p ∣ a p) : Frame A k s a := by
  have h := u.size
  have h1 := u.width
  refine ⟨by omega,h1,?_,?_,ha⟩
  · exact fun p hp => ⟨(hs p hp).1,(hs p hp).2.1,(hs p hp).2.2.1⟩
  · intro p hp
    obtain ⟨_,hkp,_,hl⟩ := hs p hp
    refine ⟨h1,by omega,?_⟩
    have he : 4*(p:ℝ) ≤ (A:ℝ)*((p-k:ℕ):ℝ) := by
      rw [Nat.cast_sub hkp.le]
      linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) p),
        mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) A)]
    exact_mod_cast he

end

/-!
## Comparison with the zero frequency
-/

section

variable {A K D C T k N : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {η : ℝ}

theorem Thresholds.active (u : Thresholds A K D T C η) (r : Frame A k s a)
    (he : 0 < η) (hk : K ≤ k) (hd : D ≤ s.card) :
    2 ≤ (modulus s:ℝ)^(η/2) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := r.two; omega)
  have hm : (k:ℝ) ≤ modulus s :=
    (le_self_pow₀ hk' (by have := u.count; omega)).trans r.mod_lower
  exact (by linarith [total_one u.width 0] : (2:ℝ) ≤ 4*total A 0).trans
    ((u.power k hk).trans (Real.rpow_le_rpow (by positivity) hm (by positivity)))

theorem Thresholds.growth (u : Thresholds A K D T C η) (r : Frame A k s a)
    (he : 0 < η) (hk : K ≤ k) (hd : D ≤ s.card) :
    4*(total A 0)^s.card ≤ (modulus s:ℝ)^η := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := r.two; omega)
  have hl : 4*total A 0 ≤ (k:ℝ)^η :=
    (u.power k hk).trans (Real.rpow_le_rpow_of_exponent_le hk' (by linarith))
  have hp : 0 ≤ total A 0 := by linarith [total_one u.width 0]
  apply le_trans _ (Real.rpow_le_rpow (by positivity) r.mod_lower he.le)
  rw [← Real.rpow_natCast_mul (by positivity),mul_comm _ η,Real.rpow_mul_natCast (by positivity)]
  have hw := pow_le_pow_left₀ (by positivity) hl s.card
  rw [mul_pow] at hw
  exact (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num) (by have := u.count; omega)) (by positivity)).trans hw

theorem Thresholds.far (u : Thresholds A K D T C η) (r : Frame A k s a)
    (he : 0 < η) (hk : K ≤ k) (hd : D ≤ s.card) (hN : (modulus s:ℝ)^(2*η) ≤ N) :
    (modulus s:ℝ)^η * (total A 0)^s.card ≤ (N:ℝ)/4 := by
  have hp : 0 < (modulus s:ℝ) := by exact_mod_cast r.mod_pos
  rw [two_mul,Real.rpow_add hp] at hN
  linarith [mul_le_mul_of_nonneg_left (u.growth r he hk hd) (Real.rpow_nonneg hp.le η)]

theorem Thresholds.error (u : Thresholds A K D T C η) (r : Frame A k s a)
    (he : 0 < η) (hk : K ≤ k) (hd : D ≤ s.card) (hN : (modulus s:ℝ)^(2*η) ≤ N) :
    ‖(∑ i ∈ range N, test A k s a (i+1)) - N‖ ≤ (N:ℝ)/2 := by
  apply (r.error N he u.classes (u.active r he hk hd)).trans
  linarith [u.far r he hk hd hN,
    mul_le_mul_of_nonneg_left (u.close s.card hd) (Nat.cast_nonneg (α:=ℝ) N)]

end

/-!
## A uniform lower bound on the number of hits
-/

section

def hits (k N : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun m => ∀ p ∈ s, k < a p * m % p

variable {A K D T C k N : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {η : ℝ}

theorem Frame.test_hits (r : Frame A k s a) (N : ℕ) :
    ∑ i ∈ range N, test A k s a (i+1) = ∑ m ∈ hits k N s a, test A k s a m := by
  have hx : ∑ m ∈ hits k N s a, test A k s a m = ∑ m ∈ Icc 1 N, test A k s a m :=
    sum_filter_of_ne fun _ _ => r.hit
  rw [hx]
  refine sum_bij' (fun i _ => i+1) (fun m _ => m-1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro m hm
    rw [mem_Icc] at hm
    rw [mem_range]
    omega
  · intro i _
    omega
  · intro m hm
    rw [mem_Icc] at hm
    omega
  · exact fun _ _ => rfl

theorem Frame.test_norm (r : Frame A k s a) (m : ℕ) :
    ‖test A k s a m‖ ≤ (total A 0)^s.card := by
  rw [test_expansion]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,phase_norm,one_mul]
  exact r.amp_total (by intro h hh; exact hh)

theorem Thresholds.count_hits (u : Thresholds A K D T C η) (r : Frame A k s a)
    (he : 0 < η) (hk : K ≤ k) (hd : D ≤ s.card) (hN : (modulus s:ℝ)^(2*η) ≤ N) :
    (N:ℝ)/2 ≤ ((hits k N s a).card:ℝ) * (total A 0)^s.card := by
  let v := ∑ i ∈ range N, test A k s a (i+1)
  have ht : ‖v‖ ≤ ((hits k N s a).card:ℝ) * (total A 0)^s.card := by
    rw [show v = _ from r.test_hits N]
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ _ => r.test_norm _
  have he' : ‖v-N‖ ≤ (N:ℝ)/2 := u.error r he hk hd hN
  have hw := norm_sub_le v (v-N)
  rw [sub_sub_cancel,Complex.norm_natCast] at hw
  linarith

end

end Erdos451.Fourier

/-!
# Simultaneous interval hits from the bounded-cluster estimate
-/

namespace Erdos451

open Finset Fourier

/-- The constant in the count depends only on the allowed fraction.
All multipliers, prime sets and lengths are uniform above the thresholds. -/
theorem simultaneous_count (hc : ClusterBound) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ η : ℝ, 0 < η → η < 1 →
      ∃ K D : ℕ, ∀ (k N : ℕ) (s : Finset ℕ) (a : ℕ → ℕ),
        K ≤ k → D ≤ s.card →
        (∀ p ∈ s, Nat.Prime p ∧ k < p ∧ p < 2*k ∧ δ*p ≤ (p:ℝ)-k) →
        (∀ p ∈ s, ¬ p ∣ a p) →
        ((∏ p ∈ s, p : ℕ) : ℝ)^(2*η) ≤ N →
        (N:ℝ)/2 ≤ ((hits k N s a).card:ℝ) * L^s.card := by
  obtain ⟨A,hA,hd⟩ := width_choice hδ
  refine ⟨total A 0,total_one hA 0,?_⟩
  intro η he hu
  obtain ⟨K,D,T,C,u⟩ := Fourier.choose hc hA he hu
  refine ⟨K,D,?_⟩
  intro k N s a hk hs hp ha hN
  exact u.count_hits (u.frame hd hk hp ha) he hk hs hN

theorem simultaneous_strict (hc : ClusterBound) {δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) (hη' : η < 1) :
    ∃ K D : ℕ, ∀ (k N : ℕ) (s : Finset ℕ) (a : ℕ → ℕ),
      K ≤ k → D ≤ s.card →
      (∀ p ∈ s, Nat.Prime p ∧ k < p ∧ p < 2*k ∧ δ*p ≤ (p:ℝ)-k) →
      (∀ p ∈ s, ¬ p ∣ a p) →
      ((∏ p ∈ s, p : ℕ) : ℝ)^(2*η) ≤ N →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ ∀ p ∈ s, k < a p*m % p := by
  obtain ⟨L,_,hL⟩ := simultaneous_count hc hδ
  obtain ⟨K,D,h⟩ := hL η hη hη'
  refine ⟨K,D,?_⟩
  intro k N s a hk hd hs ha hN
  have hp : 0 < ∏ p ∈ s, p := prod_pos fun p ht => (hs p ht).1.pos
  have hN' : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hN
  have hne : (hits k N s a).Nonempty := by
    by_contra hc'
    have he := h k N s a hk hd hs ha hN
    rw [not_nonempty_iff_eq_empty.mp hc',card_empty,Nat.cast_zero,zero_mul] at he
    linarith
  obtain ⟨m,hm⟩ := hne
  obtain ⟨h1,h2⟩ := mem_filter.mp hm
  exact ⟨m,(mem_Icc.mp h1).1,(mem_Icc.mp h1).2,h2⟩

theorem simultaneous_hits (hc : ClusterBound) {δ η : ℝ} (hδ : 0 < δ) (_hδ' : δ < 1)
    (hη : 0 < η) (hη' : η < 1) :
    ∃ K D : ℕ, ∀ (k N : ℕ) (s : Finset ℕ) (a : ℕ → ℕ),
      K ≤ k → D ≤ s.card →
      (∀ p ∈ s, Nat.Prime p ∧ k < p ∧ p < 2*k ∧ δ*p ≤ (p:ℝ)-k) →
      (∀ p ∈ s, ¬ p ∣ a p) →
      ((∏ p ∈ s, p : ℕ) : ℝ)^(2*η) ≤ N →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ ∀ p ∈ s, k < a p*m % p ∨ a p*m % p = 0 := by
  obtain ⟨K,D,h⟩ := simultaneous_strict hc hδ hη hη'
  refine ⟨K,D,?_⟩
  intro k N s a hk hd hs ha hN
  obtain ⟨m,hm,hn,hh⟩ := h k N s a hk hd hs ha hN
  exact ⟨m,hm,hn,fun p hp => Or.inl (hh p hp)⟩

end Erdos451
