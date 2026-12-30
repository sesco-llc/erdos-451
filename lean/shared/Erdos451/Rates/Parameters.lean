module

public import Erdos451.Rates.Schedule
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The price schedule at the given logarithmic height
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates

open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective
open Filter MvPolynomial
open JetCount
open Fintype (card)
open Real

/-- Take q to be a multiple of s³U. This keeps T integral for arbitrary
integer lengths s and allows a real height H. -/
theorem choose_params {s b U : ℕ} (hu : 0 < U) {H : ℝ}
    (hs : 10^10 ≤ (s : ℝ)) (hb : ∃ e : ℕ, b = 2^e)
    (he : exp ((s : ℝ)^300) ≤ (b : ℝ))
    (h₁ : 2 * (s : ℝ)^3 * U ≤ H) (h₂ : exp (1000 * (b : ℝ)^10000) ≤ H) :
    ∃ P : Params, P.s = s ∧ P.k = b ∧ P.H = H ∧ U ∣ P.T := by
  have s1 : (1 : ℝ) ≤ s := by linarith only [hs]
  have sp : 0 < (s : ℝ) := lt_of_lt_of_le zero_lt_one s1
  have s3 := one_le_pow₀ (n := 3) s1
  have hp : 0 < H := (exp_pos _).trans_le h₂
  have u1 : (1 : ℝ) ≤ U := by exact_mod_cast hu
  have su : 1 ≤ (s : ℝ)^3 * U := one_le_mul_of_one_le_of_one_le s3 u1
  have h3 := one_le_pow₀ (n := 3) (show 1 ≤ H by linarith only [su, h₁])
  let n := ⌈H^3⌉₊
  have nlo : H^3 ≤ n := Nat.le_ceil _
  have nhi : (n : ℝ) ≤ 2 * H^3 :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [h3])
  let X := exp (log H / 1000)
  have eq : H = X^1000 := by
    unfold X
    rw [← exp_nat_mul, Nat.cast_ofNat, show (1000 : ℝ) * (log H / 1000) = log H by ring,
      exp_log hp]
  have low : exp ((b : ℝ)^10000) ≤ X := by
    rw [show X = exp (log H / 1000) from rfl, exp_le_exp,
      le_div_iff₀ (by norm_num : (0:ℝ) < 1000), mul_comm]
    exact (le_log_iff_exp_le hp).mpr h₂
  refine ⟨⟨s,b,H,X,s^3*U*n,b^6*U*n,hs,hb,he,low,eq,?_,?_,?_⟩,rfl,rfl,rfl,dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    exact nlo.trans (le_mul_of_one_le_left (by positivity) su)
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (s : ℝ)^3 * U * (2 * H^3) := mul_le_mul_of_nonneg_left nhi (by positivity)
      _ = (2 * (s : ℝ)^3 * U) * H^3 := by ring
      _ ≤ H * H^3 := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = H^4 := by ring
  · push_cast
    field_simp

private lemma exp_pow (n : ℕ) : exp n ≤ ((2^(2*n) : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul, ← mul_one (n : ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_three.le.trans (by norm_num)) _

private lemma exp_digits (s : ℕ) : exp ((s : ℝ)^300) ≤ Price.digits s := by
  rw [← Nat.cast_pow]
  exact exp_pow _

private lemma exp_height (k : ℕ) :
    exp (1000 * (k : ℝ)^10000) ≤ ((2^(4000*k^10000) : ℕ) : ℝ) := by
  have h := exp_pow (1000 * k^10000)
  rw [← mul_assoc, show (2:ℕ)*1000 = 2000 from rfl] at h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.trans (Nat.cast_le.mpr
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))))

private lemma halve_threshold {m n : ℕ} {L : ℝ}
    (hm : 2 ≤ m) (hL : ((2*n:ℕ) : ℝ) ≤ L) :
    (n : ℝ) ≤ (1 - 1 / (2*(m : ℝ))) * L := by
  rw [Nat.cast_mul,Nat.cast_ofNat] at hL
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hl : 0 ≤ L := le_trans (by positivity) hL
  calc
    _ ≤ (1/2 : ℝ) * L := by linarith only [hL]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hl
      rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))]
      linarith only [hm']

set_option exponentiation.threshold 10000 in
/-- The arithmetic height and the exception degree fit one common schedule. -/
theorem schedule_at {width : ℕ → ℕ → ℕ} {m B : ℕ} {L : ℝ}
    (hw : Fits width) (hsamp : Sampling.WeightedSeed) (hm : 2 ≤ m) (hB : 1 ≤ B)
    (hL : (Price.threshold m (width m B) : ℝ) ≤ L) :
    ∃ P : Params, P.H = (1 - 1 / (2*(m : ℝ))) * L ∧
      Schedule P m (40000*m) (Price.frames m B) ((40000*m)^2) (Price.unit m (width m B))
        (Price.degree m (width m B)) := by
  let s := width m B
  let H := (1 - 1 / (2*(m : ℝ))) * L
  let U := Price.unit m s
  let d := Price.degree m s
  obtain ⟨hs,he,hb,hseed⟩ := hw m B hm hB
  have hu : 0 < U := by unfold U Price.unit Price.scale; positivity
  unfold Price.threshold at hL
  have hl := halve_threshold hm hL
  have h₁ : 2 * (s:ℝ)^3 * U ≤ H := by
    rw [← Nat.cast_ofNat (R:=ℝ) (n:=2), ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul]
    exact le_trans (Nat.cast_le.mpr (Nat.le_add_left _ _)) hl
  have h₂ : exp (1000 * (Price.digits s : ℝ)^10000) ≤ H := by
    refine (exp_height _).trans (le_trans ?_ hl)
    exact Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hd : (d:ℝ)^1000 ≤ H := by
    rw [← Nat.cast_pow]
    exact le_trans (Nat.cast_le.mpr
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))) hl
  obtain ⟨P,hps,hpk,hph,hdv⟩ := choose_params hu
    (show 10^10 ≤ (s:ℝ) by exact_mod_cast hs) ⟨_, rfl⟩ (exp_digits s) h₁ h₂
  refine ⟨P,hph,hm,rfl,rfl,hsamp,?_,?_,?_,?_,?_,hdv,?_⟩
  · rw [hps]; exact hseed
  · rw [hps]; rfl
  · rw [hps]; rfl
  · rw [hps]; exact he
  · rw [hpk]; exact hb
  · apply le_of_pow_le_pow_left₀ (by decide : 1000 ≠ 0) P.X_pos.le
    rw [← P.H_eq,hph]
    exact hd

end Erdos451.Rates
