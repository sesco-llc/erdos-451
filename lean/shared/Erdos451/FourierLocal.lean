module

public import Erdos451.FourierPhase

@[expose] public section

/-!
# Choice of interval widths and shift
-/

noncomputable section

namespace Erdos451.Fourier

open Finset Real
open scoped ComplexConjugate

section

def width (A p : ℕ) := p / A

def shift (A p : ℕ) := p / (4*A)

def radius (A : ℕ) : ℝ := 1/(8*(A:ℝ))

def rho (A : ℕ) : ℝ := 1 - (radius A)^2

def weight (A k p : ℕ) : ℤ → ℂ := coeff k p (width A p) (shift A p)

structure Room (A k p : ℕ) : Prop where
  pos : 1 ≤ A
  size : 8*A ≤ p
  space : 4*p ≤ A*(p-k)

variable {A k p : ℕ}

theorem radius_pos (ha : 1 ≤ A) : 0 < radius A := by unfold radius; positivity

theorem rho_lower (ha : 1 ≤ A) : 1/2 ≤ rho A := by
  have hp : 1 ≤ (A:ℝ) := by exact_mod_cast ha
  have h : radius A ≤ 1/8 := by
    rw [radius,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  unfold rho
  nlinarith [radius_pos ha]

theorem rho_pos (ha : 1 ≤ A) : 0 < rho A := by linarith [rho_lower ha]

theorem rho_lt (ha : 1 ≤ A) : rho A < 1 := by
  unfold rho
  have := radius_pos ha
  linarith [sq_pos_of_pos this]

theorem Room.p_pos (r : Room A k p) : 0 < p := by have := r.pos; have := r.size; omega

theorem Room.h_pos (r : Room A k p) : 0 < width A p :=
  Nat.div_pos (by have := r.size; omega) r.pos

theorem Room.h_lower (r : Room A k p) : (p:ℝ) ≤ 2*A*width A p := by
  have h := Nat.mod_add_div p A
  have h' := Nat.mod_lt p r.pos
  exact_mod_cast (show p ≤ 2*A*width A p by
    rw [width,mul_assoc]
    have := r.size
    omega)

theorem Room.j_lower (r : Room A k p) : (p:ℝ) ≤ 8*A*shift A p := by
  have h := Nat.mod_add_div p (4*A)
  have h' := Nat.mod_lt p (by have := r.pos; omega : 0 < 4*A)
  exact_mod_cast (show p ≤ 8*A*shift A p by
    rw [shift,show 8*A=2*(4*A) by omega,mul_assoc]
    have := r.size
    omega)

theorem j_upper (A p : ℕ) : 4*(A:ℝ)*shift A p ≤ p := by
  exact_mod_cast Nat.mul_div_le p (4*A)

theorem Room.fit (r : Room A k p) : k+2*width A p+shift A p+2 ≤ p := by
  have h := Nat.mul_div_le p A
  have h' := Nat.mul_div_le p (4*A)
  have hs := r.space
  have hp := r.p_pos
  have hk : k ≤ p := by
    by_contra! hc
    rw [Nat.sub_eq_zero_of_le hc.le,mul_zero] at hs
    omega
  have he : 2*width A p+shift A p+2 ≤ p-k := by
    apply Nat.le_of_mul_le_mul_left _ r.pos
    rw [mul_add,mul_add,mul_left_comm A 2,width,shift]
    rw [mul_assoc] at h'
    rw [mul_comm A 2]
    have := r.size
    omega
  omega

end

/-!
## Quadratic decay and a strict spectral gap
-/

section

variable {A k p : ℕ} {h : ℤ}

theorem abs_int (h : ℤ) : |(h:ℝ)| = h.natAbs := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem abs_frequency (h : ℤ) (p : ℕ) : |-(h:ℝ)/p| = (h.natAbs:ℝ)/p := by
  rw [abs_div,abs_neg,abs_int,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ))]

theorem Room.amp_bound (r : Room A k p) (hh : h ∈ labels p) (hn : h ≠ 0) :
    ‖amp (width A p) (-(h:ℝ)/p)‖ ≤ (A:ℝ)/h.natAbs := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast r.p_pos
  have hh' : 0 < (width A p:ℝ) := by exact_mod_cast r.h_pos
  have hn' : 0 < (h.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hl : |-(h:ℝ)/p| ≤ 1/2 := by
    rw [abs_frequency,div_le_div_iff₀ hp (by norm_num),one_mul,mul_comm]
    exact_mod_cast (label_spec hh).1
  have hw := wave_power (width A p) hl
  rw [abs_frequency,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hp,one_mul] at hw
  rw [amp,norm_div,Complex.norm_natCast,div_le_div_iff₀ hh' hn']
  linarith [r.h_lower]

theorem Room.power (r : Room A k p) (hh : h ∈ labels p) (hn : h ≠ 0) :
    ‖weight A k p h‖ ≤ (A:ℝ)^2/(h.natAbs:ℝ)^2 := by
  rw [weight,← div_pow]
  exact (coeff_amp _ _ _ _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (r.amp_bound hh hn) _)

theorem Room.gap (r : Room A k p) (hh : h ∈ labels p) (hn : h ≠ 0) :
    ‖weight A k p h‖ ≤ rho A := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast r.p_pos
  have ha : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A from r.pos)
  have hn' : 1 ≤ (h.natAbs:ℝ) := by exact_mod_cast (show 1 ≤ h.natAbs by omega)
  rcases le_total (h.natAbs:ℝ) (2*A) with h1|h1
  · apply (coeff_blend r.h_pos _ _ _ _).trans
    apply blend_gap (radius_pos r.pos).le
    · rw [abs_mul,abs_frequency,abs_of_nonneg (by positivity : 0 ≤ (shift A p:ℝ)),
        ← mul_div_assoc,radius,div_le_div_iff₀ (by positivity) hp]
      linarith [r.j_lower.trans
        (le_mul_of_one_le_right (by positivity) hn')]
    · rw [abs_mul,abs_frequency,abs_of_nonneg (by positivity : 0 ≤ (shift A p:ℝ)),
        ← mul_div_assoc,div_le_div_iff₀ hp (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (shift A p:ℝ)),j_upper A p]
  · apply (r.power hh hn).trans
    apply le_trans _ (rho_lower r.pos)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by positivity) h1 2]

end

/-!
## Support of a positive discrete convolution
-/

section

def atom (p H x r e : ℕ) (h : ℤ) : ℂ :=
  phase (((x:ℝ)-r)*h/p) * amp H (-(h:ℝ)/p) ^ e

def localSum (A k p x : ℕ) : ℂ :=
  ∑ h ∈ labels p, phase ((x:ℝ)*h/p) * weight A k p h

variable {A k p H J x r e : ℕ}

theorem atom_succ (p H x r e : ℕ) (h : ℤ) :
    atom p H x r (e+1) h = (∑ i ∈ range H, atom p H x (r+i) e h) / H := by
  have he (i : ℕ) :
      phase (((x:ℝ)-((r+i:ℕ):ℝ))*h/p) =
      phase (((x:ℝ)-r)*h/p) * phase (i*(-(h:ℝ)/p)) := by
    rw [← phase_add,Nat.cast_add]
    congr 1
    ring
  simp only [atom,he,← sum_mul,← mul_sum]
  rw [pow_succ]
  unfold amp wave
  ring

theorem atom_vanish (hp : r+e*H < p) (hx : x%p < r) :
    ∑ h ∈ labels p, atom p H x r e h = 0 := by
  induction e generalizing r with
  | zero =>
    simp only [atom,pow_zero,mul_one]
    exact complete (by omega) (ne_of_lt hx)
  | succ e ih =>
    simp_rw [atom_succ]
    rw [← sum_div,sum_comm]
    have hz : ∀ i ∈ range H, ∑ h ∈ labels p, atom p H x (r+i) e h = 0 := by
      intro i hi
      rw [mem_range] at hi
      rw [Nat.succ_mul] at hp
      exact ih (by omega) (by omega)
    rw [sum_eq_zero hz,zero_div]

theorem local_split (k p H J x : ℕ) (h : ℤ) :
    phase ((x:ℝ)*h/p) * coeff k p H J h =
    (atom p H x (k+1) 2 h + atom p H x (k+1+J) 2 h) / 2 := by
  have he (r : ℕ) :
      phase (((x:ℝ)-r)*h/p) =
      phase ((x:ℝ)*h/p) * phase (r*(-(h:ℝ)/p)) := by
    rw [← phase_add]
    congr 1
    ring
  simp only [coeff,atom,he]
  simp only [Nat.cast_add,Nat.cast_one,add_mul,phase_add,blend]
  ring

theorem Room.local_vanish (r : Room A k p) (hx : x%p ≤ k) :
    localSum A k p x = 0 := by
  have hp := r.fit
  simp only [localSum,weight,local_split,← sum_div,sum_add_distrib]
  rw [atom_vanish (by omega) (by omega),atom_vanish (by omega) (by omega),add_zero,zero_div]

theorem Room.constant (r : Room A k p) : weight A k p 0 = 1 := coeff_zero r.h_pos _ _ _

end

/-!
## A telescoping estimate on either side of a centered interval
-/

section

theorem inv_square (x : ℝ) (hx : 1 ≤ x) :
    1/x^2 ≤ 2/x - 2/(x+1) := by
  have hp : 0 < x := by linarith
  field_simp
  linarith

theorem inv_tail (T p : ℕ) :
    (∑ i ∈ range p, (1:ℝ)/((T+i+1:ℕ):ℝ)^2) ≤ 2/(T+1) := by
  let f (i : ℕ) : ℝ := 2/((T+i+1:ℕ):ℝ)
  apply le_trans (b := ∑ i ∈ range p, (f i - f (i+1)))
  · apply sum_le_sum
    intro i _
    have e : (T+(i+1)+1:ℕ) = T+i+1+1 := by omega
    unfold f
    rw [e,Nat.cast_add (T+i+1) 1,Nat.cast_one]
    apply inv_square
    exact_mod_cast (show 1 ≤ T+i+1 by omega)
  · rw [sum_range_sub']
    apply sub_le_self _ (by unfold f; positivity) |>.trans
    simp [f]

def tail (p T : ℕ) : Finset ℤ := (labels p).filter fun h => T < h.natAbs

theorem tail_subset (T p : ℕ) :
    tail p T ⊆ (range p).image (fun i : ℕ => ((T+i+1:ℕ):ℤ)) ∪
      (range p).image (fun i : ℕ => -((T+i+1:ℕ):ℤ)) := by
  intro h hh
  obtain ⟨hl,ht⟩ := mem_filter.mp hh
  have hw := (label_spec hl).1
  apply mem_union.mpr
  rcases le_total 0 h with hp|hp
  · exact Or.inl (mem_image.mpr ⟨h.natAbs-T-1,mem_range.mpr (by omega),by omega⟩)
  · exact Or.inr (mem_image.mpr ⟨h.natAbs-T-1,mem_range.mpr (by omega),by omega⟩)

theorem tail_sum (T p : ℕ) : (∑ h ∈ tail p T, (1:ℝ)/(h.natAbs:ℝ)^2) ≤ 4/(T+1) := by
  let f (h : ℤ) : ℝ := 1/(h.natAbs:ℝ)^2
  let S := (range p).image (fun i : ℕ => ((T+i+1:ℕ):ℤ))
  let U := (range p).image (fun i : ℕ => -((T+i+1:ℕ):ℤ))
  have hs : ∑ h ∈ S, f h ≤ 2/(T+1) := by
    unfold S
    apply (sum_image_le_of_nonneg (by intros; unfold f; positivity)).trans
    simpa only [f,Int.natAbs_natCast] using inv_tail T p
  have hu : ∑ h ∈ U, f h ≤ 2/(T+1) := by
    unfold U
    apply (sum_image_le_of_nonneg (by intros; unfold f; positivity)).trans
    simpa only [f,Int.natAbs_neg,Int.natAbs_natCast] using inv_tail T p
  change ∑ h ∈ tail p T, f h ≤ _
  apply (sum_le_sum_of_subset_of_nonneg (tail_subset T p)
    (by intros; unfold f; positivity)).trans
  have hi : 0 ≤ ∑ h ∈ S ∩ U, f h := sum_nonneg (by intros; unfold f; positivity)
  have he := sum_union_inter (s₁:=S) (s₂:=U) (f:=f)
  change ∑ h ∈ S ∪ U, f h ≤ _
  rw [show (4:ℝ)/(T+1) = 2/(T+1)+2/(T+1) by ring]
  linarith

end

/-!
## Summable weights for the classes of large labels
-/

section

def retain (T : ℕ) (h : ℤ) : ℤ := if T < h.natAbs then h else 0

def large (p T : ℕ) : Finset ℤ := insert 0 (tail p T)

def cost (A k p : ℕ) (h : ℤ) : ℝ := if h=0 then 1 else ‖weight A k p h‖ / rho A

def total (A T : ℕ) : ℝ := 1 + 4*(A:ℝ)^2 / rho A / (T+1)

variable {A k p T : ℕ} {h h' : ℤ}

theorem retain_mem (T : ℕ) (hh : h ∈ labels p) : retain T h ∈ large p T := by
  simp only [retain,large,tail,mem_insert,mem_filter]
  split <;> simp_all

theorem retain_zero (h : ℤ) : retain 0 h = h := by
  unfold retain
  split <;> omega

theorem retain_diff (he : retain T h = retain T h') : (h-h').natAbs ≤ 2*T := by
  unfold retain at he
  split at he <;> split at he <;> omega

theorem cost_nonneg (ha : 1 ≤ A) (k p : ℕ) (h : ℤ) : 0 ≤ cost A k p h := by
  have := rho_pos ha
  unfold cost
  split <;> positivity

theorem total_one (ha : 1 ≤ A) (T : ℕ) : 1 ≤ total A T := by
  have := rho_pos ha
  unfold total
  exact le_add_of_nonneg_right (by positivity)

theorem Room.local_mass (r : Room A k p) (T : ℕ) :
    ∑ h ∈ large p T, cost A k p h ≤ total A T := by
  have hr := rho_pos r.pos
  have hz : (0:ℤ) ∉ tail p T := by simp [tail]
  have hc : cost A k p 0 = 1 := by simp [cost]
  rw [large,sum_insert hz,hc,total]
  apply add_le_add_right
  calc
    _ ≤ ∑ h ∈ tail p T, (A:ℝ)^2/rho A * (1/(h.natAbs:ℝ)^2) := by
      apply sum_le_sum
      intro h hh
      obtain ⟨hl,ht⟩ := mem_filter.mp hh
      have hn : h ≠ 0 := by omega
      rw [cost,ite_eq_right hn]
      exact (div_le_div_of_nonneg_right (r.power hl hn) hr.le).trans_eq (by ring)
    _ = (A:ℝ)^2/rho A * ∑ h ∈ tail p T, 1/(h.natAbs:ℝ)^2 := (mul_sum ..).symm
    _ ≤ (A:ℝ)^2/rho A * (4/(T+1)) :=
      mul_le_mul_of_nonneg_left (tail_sum T p) (by positivity)
    _ = _ := by ring

theorem Room.label_cost (r : Room A k p) (hh : h ∈ labels p) (T : ℕ) :
    ‖weight A k p h‖ ≤ (if h=0 then 1 else rho A) * cost A k p (retain T h) := by
  by_cases hn : h=0
  · simp [hn,r.constant,retain,cost]
  rw [ite_eq_right hn,retain]
  split
  · rw [cost,ite_eq_right hn,mul_div_cancel₀ _ (rho_pos r.pos).ne']
  · simpa [cost] using r.gap hh hn

end

end Erdos451.Fourier
