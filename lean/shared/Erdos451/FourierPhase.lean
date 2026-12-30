module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Characters and a geometric sum on a centered interval

The character identities and geometric sum estimates below bound the
Fourier coefficients used in the prime avoidance argument.
-/

noncomputable section

namespace Erdos451.Fourier

open Finset Real
open scoped ComplexConjugate

section

def phase (t : ℝ) := Complex.exp ((↑(2*π*t):ℂ)*Complex.I)

def wave (H : ℕ) (t : ℝ) := ∑ a ∈ range H, phase (a*t)

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_int (n : ℤ) : phase n = 1 := by
  unfold phase
  rw [← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_neg (t : ℝ) : phase (-t) = conj (phase t) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp [mul_neg,map_ofNat]

theorem phase_sub (s t : ℝ) : phase (s-t) = phase s * conj (phase t) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

theorem phase_nat_mul (n : ℕ) (t : ℝ) : phase (n*t) = phase t ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_fract (t : ℝ) : phase (Int.fract t) = phase t := by
  rw [Int.fract,phase_sub,phase_int,map_one,mul_one]

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_geom (q : ℕ) (t : ℝ) :
    wave q t * (phase t-1) = phase (q*t) - 1 := by
  simpa only [wave,phase_nat_mul] using geom_sum_mul (phase t) q

theorem phase_lower_half {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    4*t ≤ ‖phase t-1‖ := by
  have h : 2*t ≤ sin (π*t) := by
    have he : 2/π*(π*t) = 2*t := by field_simp
    rw [← he]
    exact Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have hi : (phase (t/2)).im = sin (π*t) := by
    unfold phase
    rw [Complex.exp_ofReal_mul_I_im]
    congr 1
    ring
  have he : phase t-1 = phase (t/2)*(phase (t/2)-conj (phase (t/2))) := by
    rw [mul_sub,← phase_add,← phase_sub,sub_self,phase_zero,show t/2+t/2=t by ring]
  rw [he,norm_mul,phase_norm,one_mul]
  apply le_trans _ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,Complex.conj_im,hi]
  exact (by linarith : 4*t ≤ sin (π*t) - -sin (π*t)).trans (le_abs_self _)

theorem phase_lower_interval {t δ : ℝ} (hd : 0 ≤ δ) (ht : δ ≤ t) (hu : t ≤ 1-δ) :
    4*δ ≤ ‖phase t-1‖ := by
  rcases le_total t (1/2) with h|h
  · exact (by linarith : 4*δ ≤ 4*t).trans (phase_lower_half (hd.trans ht) h)
  have h1 : phase 1 = 1 := by simpa using phase_int 1
  have he : ‖phase (1-t)-1‖ = ‖phase t-1‖ := by
    rw [phase_sub,h1,one_mul,← Complex.norm_conj (phase t-1),map_sub,map_one]
  rw [← he]
  exact (by linarith : 4*δ ≤ 4*(1-t)).trans (phase_lower_half (by linarith) (by linarith))

private theorem wave_grid_pos {n q : ℕ} (hn : 0 < n) (ht : n < q) :
    wave q ((n:ℝ)/q) = 0 := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast hn.trans ht
  have he : phase ((n:ℝ)/q) ≠ 1 := by
    have hh : (n:ℝ) < q := by exact_mod_cast ht
    have hn' : 0 < (n:ℝ)/q := by positivity
    have ht' : (n:ℝ)/q < 1 := (div_lt_one hq).mpr hh
    have hmin : 0 < min ((n:ℝ)/q) (1-(n:ℝ)/q) := lt_min hn' (by linarith)
    have hl := phase_lower_interval hmin.le (min_le_left _ _)
      (by linarith [min_le_right ((n:ℝ)/q) (1-(n:ℝ)/q)])
    intro h
    rw [h,sub_self,norm_zero] at hl
    linarith
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr he)
  rw [wave_geom,mul_div_cancel₀ _ hq.ne']
  simpa using sub_eq_zero.mpr (phase_int (n:ℤ))

theorem wave_grid {a b q : ℕ} (ha : a < q) (hb : b < q) (hne : a ≠ b) :
    wave q (((b:ℝ)-a)/q) = 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [← Nat.cast_sub h.le]
    exact wave_grid_pos (by omega) (by omega)
  · have he : ((b:ℝ)-a)/q = -(((a-b:ℕ):ℝ)/q) := by rw [Nat.cast_sub h.le]; ring
    have hv : wave q (((a-b:ℕ):ℝ)/q) = 0 := wave_grid_pos (by omega) (by omega)
    rw [he]
    simpa only [wave,mul_neg,phase_neg,← map_sum,map_zero] using
      congrArg (conj : ℂ → ℂ) hv

end

/-!
## Centered residue labels and orthogonality
-/

section

def labels (p : ℕ) : Finset ℤ := (range p).image fun i : ℕ => (i:ℤ) - ↑(p/2)

variable {p r x : ℕ} {h u : ℤ}

theorem zero_mem (hp : 0 < p) : 0 ∈ labels p := by
  exact mem_image.mpr ⟨p/2, mem_range.mpr (by omega), sub_self _⟩

theorem label_spec (hh : h ∈ labels p) :
    2*h.natAbs ≤ p ∧ 0 ≤ h+(↑(p/2):ℤ) ∧ h+(↑(p/2):ℤ) < p := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
  rw [mem_range] at hi
  omega

theorem label_diff (hh : h ∈ labels p) (hu : u ∈ labels p) : (h-u).natAbs < p := by
  obtain ⟨_,h1,h2⟩ := label_spec hh
  obtain ⟨_,h3,h4⟩ := label_spec hu
  omega

theorem complete (hr : r < p) (hx : x % p ≠ r) :
    ∑ h ∈ labels p, phase (((x:ℝ)-r)*h/p) = 0 := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  let t := (((x%p:ℕ):ℝ)-r)/p
  have hw : wave p t = 0 := wave_grid hr (Nat.mod_lt x (by omega)) (Ne.symm hx)
  let q := x/p
  have he : (x:ℝ) = ↑(x%p) + (p:ℝ)*q := by exact_mod_cast (Nat.mod_add_div x p).symm
  have hs : ∀ h : ℤ, phase (((x:ℝ)-r)*h/p) = phase (h*t) := by
    intro h
    rw [← mul_one (phase ((h:ℝ)*t)),← phase_int ((q:ℤ)*h),← phase_add]
    congr 1
    unfold t
    push_cast
    rw [he]
    field_simp
    ring
  simp_rw [hs]
  rw [labels,sum_image]
  · rw [wave] at hw
    simp only [Int.cast_sub,Int.cast_natCast,sub_mul,phase_sub,← sum_mul,hw,zero_mul]
  · intro i _ j _ hij
    simpa using hij

end

/-!
## A translated sum of two discrete uniforms and one independent shift
-/

section

def blend (t : ℝ) : ℂ := (1 + phase t)/2

def amp (H : ℕ) (t : ℝ) : ℂ := wave H t / H

/-- The pair of uniforms gives quadratic decay.
The extra two-point law controls the small labels. -/
def coeff (k p H J : ℕ) (h : ℤ) : ℂ :=
  let t := -(h:ℝ)/p
  phase ((k+1:ℕ)*t) * amp H t ^ 2 * blend (J*t)

theorem blend_unit (t : ℝ) : ‖blend t‖ ≤ 1 := by
  rw [blend,norm_div,Complex.norm_ofNat]
  have h := norm_add_le (1:ℂ) (phase t)
  rw [norm_one,phase_norm] at h
  linarith

theorem blend_sq (t : ℝ) : ‖blend t‖^2 + ‖phase t-1‖^2/4 = 1 := by
  have h : ‖phase t‖^2 = 1 := by rw [phase_norm,one_pow]
  rw [Complex.sq_norm,Complex.normSq_apply] at h
  rw [blend,norm_div,Complex.norm_ofNat,div_pow,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  linarith

theorem centered_lower {t : ℝ} (hu : |t| ≤ 1/2) :
    4*|t| ≤ ‖phase t-1‖ := by
  have h := phase_lower_half (abs_nonneg _) hu
  rcases le_total 0 t with hp|hp
  · simpa only [abs_of_nonneg hp] using h
  · rw [abs_of_nonpos hp,phase_neg] at h
    rwa [abs_of_nonpos hp,← Complex.norm_conj (phase t-1),map_sub,map_one]

theorem wave_unit (H : ℕ) (t : ℝ) : ‖wave H t‖ ≤ H := by
  exact (norm_sum_le _ _).trans (by simp [phase_norm])

theorem wave_power (H : ℕ) {t : ℝ} (hu : |t| ≤ 1/2) :
    ‖wave H t‖*(2*|t|) ≤ 1 := by
  have hg : ‖wave H t‖ * ‖phase t-1‖ ≤ 2 := by
    rw [← norm_mul,wave_geom]
    exact (norm_sub_le _ _).trans (by rw [phase_norm,norm_one]; norm_num)
  linarith [mul_le_mul_of_nonneg_left (centered_lower hu) (norm_nonneg (wave H t))]

theorem amp_unit {H : ℕ} (h : 0 < H) (t : ℝ) : ‖amp H t‖ ≤ 1 := by
  rw [amp,norm_div,Complex.norm_natCast]
  exact (div_le_one (by positivity)).mpr (wave_unit H t)

theorem blend_gap {t d : ℝ} (hd : 0 ≤ d) (hl : d ≤ |t|) (hu : |t| ≤ 1/2) :
    ‖blend t‖ ≤ 1-d^2 := by
  have hx : 4*d ≤ ‖phase t-1‖ := by linarith [centered_lower hu]
  nlinarith [blend_sq t,pow_le_pow_left₀ (by positivity) hx 2,sq_nonneg (‖blend t‖-1)]

theorem coeff_zero {H : ℕ} (hh : 0 < H) (k p J : ℕ) : coeff k p H J 0 = 1 := by
  simp [coeff,amp,phase_zero,wave,blend,hh.ne']

theorem coeff_norm (k p H J : ℕ) (h : ℤ) : ‖coeff k p H J h‖ =
    ‖amp H (-(h:ℝ)/p)‖^2 * ‖blend (J*(-(h:ℝ)/p))‖ := by
  simp only [coeff,norm_mul,phase_norm,one_mul,norm_pow]

theorem coeff_amp (k p H J : ℕ) (h : ℤ) :
    ‖coeff k p H J h‖ ≤ ‖amp H (-(h:ℝ)/p)‖^2 := by
  rw [coeff_norm]
  exact mul_le_of_le_one_right (sq_nonneg _) (blend_unit _)

theorem coeff_blend {H : ℕ} (hh : 0 < H) (k p J : ℕ) (h : ℤ) :
    ‖coeff k p H J h‖ ≤ ‖blend (J*(-(h:ℝ)/p))‖ := by
  rw [coeff_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (amp_unit hh _) )

end

end Erdos451.Fourier
