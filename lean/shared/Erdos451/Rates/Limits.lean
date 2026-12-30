module

public import Erdos451.Rates.Probe
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Numerical inequalities for the one-target criterion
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
open OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix

namespace Limits

variable (P : Params)

lemma s_nat : 10^10 ≤ P.s := by exact_mod_cast P.s_lo
lemma sq_le : P.k^2 ≤ P.T := by scl only [P.bounds]
lemma cube_le : P.s^3 ≤ P.k := by scl only [P.bounds]
lemma count_le : (P.k * (P.s + 1) * P.k + 1) ≤ P.Q := by scl only [P.bounds]
lemma inputs : P.Q ≤ P.T := by scl only [P.bounds]
lemma one_digit : 1 ≤ P.H / P.k := by scl only [P.bounds]

lemma large_small : (P.X^5 + 3) * ((P.k : ℝ)+1) ≤ 3 * P.X^995 := by
  scl only [P.bounds]

lemma extra : P.H / P.k + 4*((P.k:ℝ)+1) ≤ 10 / P.s * P.H := by
  scl only [P.bounds]

lemma target : (P.H / P.k + 1 + 3) * ((P.k : ℝ)+1) ≤ (1 + 10 / P.s)*P.H := by
  calc
    _ = P.H + (P.H / P.k + 4*((P.k:ℝ)+1)) := by
      have := P.k_pos
      field_simp
      ring
    _ ≤ _ := by rw [add_mul,one_mul]; exact add_le_add_right (extra P) _

lemma target_upper : 1 + 10 / (P.s : ℝ) ≤ 3 := by scl only [P.bounds]

lemma jet_cost : 3 * (order P : ℝ) + 1 ≤ P.T / (P.s : ℝ) := by
  have hr : 0 ≤ P.σ.rho * P.T := by
    unfold Scale.rho Params.σ
    positivity
  refine (add_le_add_left (mul_le_mul_of_nonneg_left
    (Nat.floor_le hr) (by norm_num : (0:ℝ) ≤ 3)) 1).trans ?_
  scl unfold [Scale.rho] only [P.bounds]

lemma row_exponent : (P.k:ℝ) + 3 * P.Q * (P.k:ℝ) ≤ P.σ.n := by
  scl only [P.bounds]

lemma dim_allowance : (P.σ.n : ℝ) + 5 * P.Q * P.X ≤ P.X^5 := by
  scl only [P.bounds]

lemma order_small : order P ≤ P.T :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (rho_le P))

lemma order_large : P.T ≤ P.k * (order P + 1) := by
  have h := (Nat.lt_floor_add_one (P.σ.rho * P.T)).le
  change 1 / (P.s : ℝ)^3 * P.T ≤ ↑(order P) + (1 : ℝ) at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' (pow_pos P.s_pos _)] at h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cube_le P) (by positivity))

end Limits

end Erdos451.Rates

