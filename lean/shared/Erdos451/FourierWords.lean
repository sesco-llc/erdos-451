module

public import Erdos451.FourierLocal
public import Erdos451.Interface
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

/-!
# Label words and their simultaneous frequencies
-/

noncomputable section

namespace Erdos451.Fourier

open Finset Real
open scoped ComplexConjugate

section

def modulus (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

def unit (s : Finset ℕ) (a : ℕ → ℕ) (p : ℕ) : ℕ := (∏ q ∈ s.erase p, q) * a p

def words (s : Finset ℕ) : Finset (s → ℤ) :=
  Fintype.piFinset fun p : s => labels p.val

def center (x : ℝ) := x - ⌊x + 1/2⌋

def freq (s : Finset ℕ) (a : ℕ → ℕ) (h : s → ℤ) : ℝ :=
  ∑ p : s, (a p.val:ℝ) * h p / p.val

def lift (s : Finset ℕ) (a : ℕ → ℕ) (h : s → ℤ) : ℤ :=
  (∑ p : s, (unit s a p.val:ℤ) * h p) - (modulus s:ℤ) * ⌊freq s a h + 1/2⌋

def support (s : Finset ℕ) (h : s → ℤ) := univ.filter fun p => h p ≠ 0

structure Frame (A k : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) : Prop where
  two : 2 ≤ k
  pos : 1 ≤ A
  bounds : ∀ p ∈ s, Nat.Prime p ∧ k < p ∧ p < 2*k
  room : ∀ p ∈ s, Room A k p
  invertible : ∀ p ∈ s, ¬ p ∣ a p

variable {A k p : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {h h' : s → ℤ}

theorem Frame.prime (r : Frame A k s a) (hp : p ∈ s) : p.Prime := (r.bounds p hp).1

theorem Frame.zero_mem (r : Frame A k s a) : 0 ∈ words s :=
  Fintype.mem_piFinset.mpr fun p => Fourier.zero_mem (r.prime p.property).pos

theorem mem_words (hh : h ∈ words s) (p : s) : h p ∈ labels p.val :=
  Fintype.mem_piFinset.mp hh p

theorem center_abs (x : ℝ) : |center x| ≤ 1/2 := by
  rw [center,abs_le]
  constructor <;> linarith [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]

theorem phase_center (x : ℝ) : phase (center x) = phase x := by
  simp [center,phase_sub,phase_int]

theorem Frame.mod_pos (r : Frame A k s a) : 0 < modulus s :=
  prod_pos fun _ hp => (r.prime hp).pos

theorem Frame.unit_good (r : Frame A k s a) (hp : p ∈ s) : ¬ p ∣ unit s a p := by
  apply (r.prime hp).not_dvd_mul _ (r.invertible p hp)
  intro hd
  obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff (r.prime hp).prime _).mp hd
  obtain ⟨hn,hq⟩ := mem_erase.mp hq
  exact hn ((Nat.dvd_prime (r.prime hq)).mp hd |>.resolve_left (r.prime hp).ne_one).symm

theorem Frame.lift_real (r : Frame A k s a) (h : s → ℤ) :
    (lift s a h:ℝ) = modulus s * center (freq s a h) := by
  rw [lift,center,mul_sub,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_sum]
  congr 1
  rw [freq,Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast (r.prime p.property).pos
  rw [unit,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,modulus,
    ← mul_prod_erase s (fun q=>q) p.property,Nat.cast_mul]
  field_simp

end

/-!
## Recovery of all labels from a centered frequency
-/

section

variable {A k : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {h h' : s → ℤ}

theorem lift_mod (a : ℕ → ℕ) (h : s → ℤ) (p : s) :
    lift s a h ≡ (unit s a p.val:ℤ) * h p [ZMOD (p.val:ℤ)] := by
  have hd : p.val ∣ modulus s := dvd_prod_of_mem (fun q => q) p.property
  have he : (p.val:ℤ) ∣ ∑ q ∈ univ.erase p, (unit s a q.val:ℤ) * h q := by
    apply Finset.dvd_sum
    intro q hq
    have hn : p.val ≠ q.val := fun h => (mem_erase.mp hq).1 (Subtype.ext h.symm)
    have hu : p.val ∣ unit s a q.val :=
      dvd_mul_of_dvd_left (dvd_prod_of_mem (fun r => r) (mem_erase.mpr ⟨hn,p.property⟩)) _
    exact dvd_mul_of_dvd_left (by exact_mod_cast hu) _
  rw [lift,← add_sum_erase _ _ (mem_univ p)]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,add_sub_assoc,add_sub_cancel_left]
  exact dvd_sub he (dvd_mul_of_dvd_left (by exact_mod_cast hd) _)

theorem lift_mod_sub (a : ℕ → ℕ) (h h' : s → ℤ) (p : s) :
    lift s a h - lift s a h' ≡ (unit s a p.val:ℤ) * (h p - h' p) [ZMOD (p.val:ℤ)] := by
  rw [mul_sub]
  exact (lift_mod a h p).sub (lift_mod a h' p)

theorem Frame.lift_injective (r : Frame A k s a) : Set.InjOn (lift s a) ↑(words s) := by
  intro h hh g hg he
  funext p
  have hc := (lift_mod_sub a h g p).symm
  rw [he,sub_self,Int.modEq_zero_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast] at hc
  have hd := ((r.prime p.property).dvd_mul.mp hc).resolve_left (r.unit_good p.property)
  have hz := Nat.eq_zero_of_dvd_of_lt hd (label_diff (mem_words hh p) (mem_words hg p))
  omega

theorem freq_zero (s : Finset ℕ) (a : ℕ → ℕ) : freq s a 0 = 0 := by simp [freq]

theorem lift_zero (s : Finset ℕ) (a : ℕ → ℕ) : lift s a 0 = 0 := by
  simp only [lift,freq_zero,zero_add]
  have he : ⌊(1:ℝ)/2⌋ = 0 := Int.floor_eq_zero_iff.mpr (by norm_num)
  rw [he]
  simp

theorem Frame.nonzero (r : Frame A k s a) (hh : h ∈ words s) (hn : h ≠ 0) :
    center (freq s a h) ≠ 0 := by
  intro hc
  apply hn
  apply r.lift_injective hh r.zero_mem
  have he := r.lift_real h
  rw [hc,mul_zero] at he
  rw [lift_zero]
  exact_mod_cast he

end

/-!
## The denominator of a frequency on its support
-/

section

def denom (s : Finset ℕ) (h : s → ℤ) := ∏ p ∈ support s h, p.val

def Near (s : Finset ℕ) (a : ℕ → ℕ) (η : ℝ) (h : s → ℤ) : Prop :=
  |center (freq s a h)| * (modulus s:ℝ)^η ≤ 1

variable {A k : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {h : s → ℤ} {η : ℝ}

theorem Frame.denom_pos (r : Frame A k s a) (h : s → ℤ) : 0 < denom s h :=
  prod_pos fun p _ => (r.prime p.property).pos

theorem Frame.denom_freq (r : Frame A k s a) (h : s → ℤ) :
    ∃ z : ℤ, (z:ℝ) = (denom s h:ℝ) * freq s a h := by
  let S := support s h
  let Q (p : s) := ∏ q ∈ S.erase p, q.val
  refine ⟨∑ p ∈ S, (Q p:ℤ) * a p.val * h p,?_⟩
  have hf : freq s a h = ∑ p ∈ S, (a p.val:ℝ) * h p / p.val := by
    apply Eq.symm
    apply sum_filter_of_ne
    intro p _ hn he
    simp [he] at hn
  rw [hf,Int.cast_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro p hp
  have hp' : 0 < (p.val:ℝ) := by exact_mod_cast (r.prime p.property).pos
  have he : denom s h = p.val * Q p := (mul_prod_erase S (fun q => q.val) hp).symm
  rw [he]
  push_cast
  field_simp

theorem Frame.denom_center (r : Frame A k s a) (h : s → ℤ) :
    ∃ z : ℤ, (z:ℝ) = (denom s h:ℝ) * center (freq s a h) := by
  obtain ⟨z,hz⟩ := r.denom_freq h
  refine ⟨z - (denom s h:ℤ)*⌊freq s a h + 1/2⌋,?_⟩
  rw [center,mul_sub,Int.cast_sub,Int.cast_mul,Int.cast_natCast,hz]

theorem Frame.denom_lower (r : Frame A k s a) (hh : h ∈ words s) (hn : h ≠ 0)
    (hc : Near s a η h) : (modulus s:ℝ)^η ≤ denom s h := by
  obtain ⟨z,hz⟩ := r.denom_center h
  have hp : 0 < (denom s h:ℝ) := by exact_mod_cast r.denom_pos h
  have hz' : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hz
    exact mul_ne_zero hp.ne' (r.nonzero hh hn) hz.symm
  have hb : 1 ≤ |(z:ℝ)| := by
    rw [abs_int]
    exact_mod_cast (show 1 ≤ z.natAbs by omega)
  rw [hz,abs_mul,abs_of_pos hp] at hb
  calc
    _ ≤ (denom s h:ℝ) * |center (freq s a h)| * (modulus s:ℝ)^η :=
      le_mul_of_one_le_left (by positivity) hb
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right hp.le hc

end

/-!
## Near frequencies involve many primes
-/

section

def base (A : ℕ) (η : ℝ) : ℝ := (rho A)^(η/2)

variable {A k : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {h : s → ℤ} {η : ℝ}

theorem Frame.mod_lower (r : Frame A k s a) : (k:ℝ)^s.card ≤ modulus s := by
  have he : k^s.card ≤ modulus s := by
    rw [← prod_const]
    exact prod_le_prod fun p hp => (r.bounds p hp).2.1.le
  exact_mod_cast he

theorem Frame.denom_upper (r : Frame A k s a) (h : s → ℤ) :
    (denom s h:ℝ) ≤ ((k:ℝ)^2)^(support s h).card := by
  have he : denom s h ≤ (k^2)^(support s h).card := by
    rw [← prod_const]
    apply prod_le_prod
    intro p _
    exact (r.bounds p.val p.property).2.2.le.trans (by nlinarith [r.two])
  exact_mod_cast he

theorem Frame.support_lower (r : Frame A k s a) (he : 0 < η)
    (hh : h ∈ words s) (hn : h ≠ 0) (hc : Near s a η h) :
    (η/2)*s.card ≤ (support s h).card := by
  have hk : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k from r.two)
  have h1 : (k:ℝ)^((s.card:ℝ)*η) ≤ (k:ℝ)^((2:ℝ)*(support s h).card) := by
    rw [Real.rpow_natCast_mul (by positivity),Real.rpow_mul_natCast (by positivity),
      Real.rpow_two]
    exact (Real.rpow_le_rpow (by positivity) r.mod_lower he.le).trans
      ((r.denom_lower hh hn hc).trans (r.denom_upper h))
  linarith [(Real.rpow_le_rpow_left_iff hk).mp h1]

theorem base_pos (ha : 1 ≤ A) (η : ℝ) : 0 < base A η :=
  Real.rpow_pos_of_pos (rho_pos ha) _

theorem base_lt (ha : 1 ≤ A) (he : 0 < η) : base A η < 1 :=
  Real.rpow_lt_one (rho_pos ha).le (rho_lt ha) (by positivity)

theorem Frame.saving (r : Frame A k s a) (he : 0 < η)
    (hh : h ∈ words s) (hn : h ≠ 0) (hc : Near s a η h) :
    (rho A)^(support s h).card ≤ (base A η)^s.card := by
  have hr := rho_pos r.pos
  rw [base,← Real.rpow_mul_natCast hr.le,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hr (rho_lt r.pos).le
    (r.support_lower he hh hn hc)

end

end Erdos451.Fourier
