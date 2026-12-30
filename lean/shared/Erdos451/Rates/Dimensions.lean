/-
Adapted from openai/math d8a83e95f2784780115951f4e26343f0de305676.
Copyright OpenAI. Distributed under the Apache 2.0 license in verification/upstream/LICENSE-math.
Changes specialize the estimates to short integral direction profiles.
-/
module

public import Erdos451.Rates.Limits
public import OAI.NumberTheory.ABC.Rational.ProbesDimensions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform dimension and aspect bounds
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
open OAI.NumberTheory.ABC.Rational.Probes

lemma order_succ (P : Params) : order P + 1 ≤ P.T := by
  have ht := div_le_self P.T_pos.le P.one_le_s
  have he : (order P : ℝ) + 1 ≤ P.T := by
    linarith only [ht, Limits.jet_cost P, Nat.cast_nonneg (α:=ℝ) (order P)]
  exact_mod_cast he

private lemma compare_degree (P : Params) {u : ℕ} (hu : u ≤ (P.k+1)*P.T) :
    u + 1 ≤ P.k^3 * (order P + 1) := by
  have hk : 3 ≤ P.k := by
    have hc : (3:ℝ) ≤ P.k := by linarith only [P.s_lo, P.s_le_k]
    exact_mod_cast hc
  calc
    _ ≤ (P.k+2)*P.T := by
      rw [show P.k+2 = P.k+1+1 by rfl,add_mul,one_mul]
      exact Nat.add_le_add hu (NeZero.pos P.T)
    _ ≤ P.k^2*P.T := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ _ := by
      rw [pow_succ P.k 2,mul_assoc]
      exact Nat.mul_le_mul_left _ (Limits.order_large P)

namespace Schedule

variable {P : Params} {m r E U d : ℕ} {β : Type} [Fintype β] [DecidableEq β]
  {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
  (h : Schedule P m r (card β) E U d) (L : Labels P m r β a j F)

include h

omit [DecidableEq β] in
lemma axes : card (Axis β r P.k) ≤ P.Q := by
  simp only [Axis,Factor,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul h.directions (Nat.add_le_add_right h.rank_bound _))) _) (Limits.count_le P)

omit [DecidableEq β] in
lemma columns : log (card (Col P β r)) ≤ 5 * P.Q * P.X := by
  have hcard : card (Col P β r) ≤ P.T ^ P.Q :=
    (Mon.card_le ..).trans ((Nat.pow_le_pow_left (order_succ P) _).trans
      (Nat.pow_le_pow_right (NeZero.pos _) h.axes))
  refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr hcard)).trans ?_
  rw [Nat.cast_pow,log_pow]
  have ht := log_le_log P.T_pos P.T_hi
  rw [log_pow] at ht
  have ht' : log (P.T:ℝ) ≤ 5*P.X := by norm_num at ht; linarith only [ht,P.log_H]
  rw [mul_comm (5:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _)


variable [Nonempty β]

lemma aspect : log (card (L.Row h.cap_pos)) ≤
    P.σ.n + log (card (Col P β r)) := by
  have hk' := NeZero.pos P.k
  have hs' := NeZero.pos P.s
  have hr : card (L.Row h.cap_pos) ≤ P.k * (P.k^3)^P.Q * card (Col P β r) := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : β, (P.k^3)^P.Q * card (Col P β r) := by
        refine Finset.sum_le_sum fun b _ => ?_
        have hb := compare_degree P (show (L.plan h.cap_pos).L P.T (order P) b ≤ _
          from Nat.sub_le ..)
        exact (compare_card _ (by positivity) hb).trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by positivity) h.axes))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ,smul_eq_mul,← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.directions)
  let hr' : Nonempty (L.Row h.cap_pos) := ⟨⟨Classical.ofNonempty,0⟩⟩
  have hk := P.k_pos
  refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr hr)).trans ?_
  rw [Nat.cast_mul,log_mul (by positivity) (Nat.cast_pos.mpr Fintype.card_pos).ne']
  apply add_le_add_left
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul hk.ne' (by positivity),log_pow,log_pow]
  refine le_trans ?_ (Limits.row_exponent P)
  push_cast
  rw [show (3:ℝ)*P.Q*P.k=P.Q*(3*(P.k:ℝ)) by ring]
  exact add_le_add (log_le_self hk.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (log_le_self hk.le)
      (by positivity)) (Nat.cast_nonneg _))

lemma row_size : log (card (L.Row h.cap_pos)) ≤ P.X^5 :=
  (h.aspect L).trans ((add_le_add_right h.columns _).trans (Limits.dim_allowance P))

omit [DecidableEq β] [Nonempty β] in
lemma col_size : log (card (Col P β r)) ≤ P.X^5 :=
  h.columns.trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (Limits.dim_allowance P))

end Schedule

end Erdos451.Rates

