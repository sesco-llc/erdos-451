module

public import Erdos451.Rates.Labels
public import Mathlib.Data.Int.ModEq
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.ABC.Effective.Bounds
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Numerical bounds for the prescribed digit budgets
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Arithmetic
open OAI.NumberTheory.ABC.Effective Real

variable (P : Params)

lemma scale_gap : (10000 : ℝ) * P.s ≤ P.k := by
  calc
    _ ≤ (P.s : ℝ) * P.s := by
      have hs : (10000 : ℝ) ≤ P.s := le_trans (by norm_num) P.s_lo
      gcongr
    _ = (P.s : ℝ)^2 := sq _ |>.symm
    _ ≤ (P.s : ℝ)^300 := pow_le_pow_right₀ P.one_le_s (by norm_num)
    _ ≤ _ := P.s_pow

lemma k_two : 2 ≤ P.k := by
  have h : (2 : ℝ) ≤ P.k := by linarith only [scale_gap P, P.one_le_s]
  exact_mod_cast h

lemma k10000 : (10000 : ℝ) ≤ P.k := by
  linarith only [scale_gap P, P.one_le_s]

lemma k_nat : P.s ≤ P.k := by exact_mod_cast P.s_le_k

lemma k_six : (P.k : ℝ)^6 ≤ P.X :=
  (pow_le_pow_right₀ P.one_le_k (show (6 : ℕ) ≤ 10000 by norm_num)).trans P.k_pow_le

lemma k_le_prime (ℓ : P.primes) : P.k^6 ≤ ℓ.val := by
  have h : (P.k : ℝ)^6 ≤ ℓ.val :=
    (k_six P).trans (P.X_le_H.trans ((le_self_pow₀ P.one_le_H (by norm_num)).trans
      (P.prime_lo ℓ)))
  exact_mod_cast h

lemma degree_room (ℓ : P.primes) {m r d : ℕ} (hm : m ≤ P.s)
    (hr : r ≤ P.s) (hd : (d : ℝ) ≤ P.X) :
    d + r^2 * (2*m+1)^2 < ℓ.val^(P.s+1) := by
  have hm' := hm.trans (k_nat P)
  have hr' := hr.trans (k_nat P)
  have hk : 10000 ≤ P.k := by exact_mod_cast k10000 P
  have h1 : r^2 * (2*m+1)^2 < P.k^6 := by
    calc
      _ ≤ P.k^2 * (3*P.k)^2 := by
        have hh : 2*m+1 ≤ 3*P.k := by omega
        gcongr
      _ = 9 * P.k^4 := by ring
      _ < P.k^2 * P.k^4 := by
        have h2 : 9 < P.k^2 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) _)
        exact Nat.mul_lt_mul_of_pos_right h2 (pow_pos (NeZero.pos P.k) _)
      _ = P.k^6 := by ring
  have h2 : ((r^2 * (2*m+1)^2 : ℕ) : ℝ) < P.X :=
    lt_of_lt_of_le (by exact_mod_cast h1) (k_six P)
  have h3 : 2 ≤ P.X := by linarith only [k10000 P,P.k_le_X]
  have h4 : (d : ℝ) + ((r^2 * (2*m+1)^2 : ℕ) : ℝ) < ℓ.val := by
    calc
      _ < P.X + P.X := add_lt_add_of_le_of_lt hd h2
      _ ≤ P.X ^ 2 := by nlinarith
      _ ≤ P.X ^ 50 := pow_le_pow_right₀ P.one_le_X (by decide)
      _ ≤ P.H ^ 50 := by have := P.X_le_H; have := P.X_pos; gcongr
      _ ≤ _ := P.prime_lo ℓ
  exact lt_of_lt_of_le (by exact_mod_cast h4)
    (Nat.le_self_pow (by omega : P.s+1 ≠ 0) ℓ.val)

def cap (ℓ : P.primes) : ℕ := ℓ.val^(P.s+1)

lemma cap_large (ℓ : P.primes) : P.k ≤ cap P ℓ :=
  (Nat.le_self_pow (show 6 ≠ 0 by decide) _).trans
    ((k_le_prime P ℓ).trans (Nat.le_self_pow (by omega) _))

lemma cap_two (ℓ : P.primes) : 2 ≤ cap P ℓ := (k_two P).trans (cap_large P ℓ)

lemma cap_height (ℓ : P.primes) : ((cap P ℓ : ℕ) : ℝ)^(P.k+7) ≤ exp (P.X^5) := by
  have hu : log (ℓ.val : ℝ) ≤ 100 * P.X := by
    have h := Real.log_le_log (show 0 < (ℓ.val : ℝ) by exact_mod_cast (P.prime ℓ).pos)
      (P.prime_hi ℓ)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, P.log_H]
  have ht : ((P.k+7 : ℕ) : ℝ) ≤ 2 * P.k := by
    push_cast
    linarith only [k10000 P]
  have hs : ((P.s+1 : ℕ) : ℝ) ≤ 2 * P.k := by
    push_cast
    linarith only [P.one_le_k, P.s_le_k]
  have hc : 0 < (cap P ℓ : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (cap_two P ℓ)
  apply (Real.log_le_iff_le_exp (pow_pos hc _)).mp
  rw [Real.log_pow, cap, Nat.cast_pow, Real.log_pow]
  calc
    _ ≤ 2*P.k * (2*P.k * (100*P.X)) := by
      have hx := P.X_pos
      gcongr
    _ ≤ 2*P.X * (2*P.X * (P.X*P.X)) := by
      have h1 : (100 : ℝ) ≤ P.X := by linarith only [k10000 P,P.k_le_X]
      have h2 := P.k_le_X
      have h3 := P.X_pos
      gcongr
    _ = 4*P.X^4 := by ring
    _ ≤ P.X * P.X^4 := by
      have h1 : (4 : ℝ) ≤ P.X := by linarith only [k10000 P,P.k_le_X]
      have h2 := P.X_pos
      gcongr
    _ = _ := by ring

lemma mass_saving {m : ℕ} (hm : 2 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    (h : P.H = (1 - 1 / (2*(m : ℝ))) * L) :
    (1 + 1 / (3 * (m : ℝ))) * P.H ≤ L := by
  have hm0 : 0 < (m : ℝ) := by positivity
  rw [h, ← mul_assoc]
  refine mul_le_of_le_one_left hL ?_
  field_simp
  nlinarith

lemma target_height {m B : ℕ} (hm : 2 ≤ m) (hB : 1 ≤ B) (hms : m ≤ P.s) (hBs : B ≤ P.s)
    {R : ℝ} (hR : 0 < R) (h : P.H = (1 - 1 / (2*(m : ℝ))) * log R) :
    2*(B : ℝ)*R^(1 - 1 / (m : ℝ)) ≤ exp (P.H - 2*(P.H/P.k)) := by
  have hm0 : 0 < (m : ℝ) := by positivity
  have hk0 := P.k_pos
  have hm' : (m : ℝ) ≤ P.s := by exact_mod_cast hms
  have hmk : 8*(m : ℝ) ≤ P.k := by linarith only [scale_gap P, hm', hm0]
  have hB0 : 0 < (B : ℝ) := by positivity
  have hBk : (B : ℝ) ≤ P.k := by exact_mod_cast hBs.trans (k_nat P)
  have hmk2 : 8 * (m : ℝ) * B ≤ P.H := by
    calc
      _ = (8*m) * (B : ℝ) := by ring
      _ ≤ (P.k : ℝ) * P.k := by gcongr
      _ = (P.k : ℝ)^2 := (sq _).symm
      _ ≤ (P.k : ℝ)^6 := pow_le_pow_right₀ P.one_le_k (by decide)
      _ ≤ _ := (k_six P).trans P.X_le_H
  have hlog0 : 0 < log R := pos_of_mul_pos_right (h ▸ P.H_pos)
    (by have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
  have hle : P.H ≤ log R := by
    rw [h]
    exact mul_le_of_le_one_left hlog0.le (sub_le_self _ (by positivity))
  have h1 : 2 * (B : ℝ) ≤ log R / (4*m) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hmk2, hle]
  have h2 : 2 * (P.H / (P.k : ℝ)) ≤ log R / (4*m) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hk0 (by positivity)).mpr
    have h0 := mul_le_mul_of_nonneg_right hmk hlog0.le
    linarith only [h0,mul_le_mul_of_nonneg_right hle hm0.le]
  have h3 : log (2*B : ℝ) ≤ log R / (4*m) :=
    (Real.log_le_self (by positivity)).trans h1
  rw [Real.rpow_def_of_pos hR, ← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have h4 : P.H = log R * (1 - 1 / (m : ℝ)) + 2 * (log R / (4*m)) := by
    rw [h]
    field_simp
    ring
  linarith only [h2,h3,h4]

end Erdos451.Rates.Arithmetic
