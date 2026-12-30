/-
Adapted from openai/math d8a83e95f2784780115951f4e26343f0de305676.
Copyright OpenAI. Distributed under the Apache 2.0 license in verification/upstream/LICENSE-math.
Changes specialize the estimates to short integral direction profiles.
-/
module

public import Erdos451.Rates.Divisor
public import Erdos451.Rates.Limits
import all OAI.NumberTheory.ABC.Rational.ProbesBounds

/-!
# Coefficient bounds in the target and replacement probes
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
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open OAI.NumberTheory.ABC.Rational.Probes

namespace Labels

variable {P : Params} {m r E U d : ℕ} {β : Type} [Fintype β] [DecidableEq β]
  {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
  (L : Labels P m r β a j F) (he : 0 < E)

lemma degree_h (b : β) :
    ((L.plan he).h P.T (order P) b).totalDegree ≤ (L.plan he).degH P.T (order P) b := by
  refine (totalDegree_finsetProd ..).trans ?_
  exact Finset.sum_le_sum fun u _ =>
    (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (L.decoder_degree u))

lemma norm_h (b : β) :
    ‖(L.plan he).h P.T (order P) b‖ ≤ exp ((L.plan he).degH P.T (order P) b) := by
  unfold WeightedPlan.degH
  rw [Nat.cast_sum, exp_sum]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (by intros; positivity) ?_)
  intro u _
  rw [Nat.cast_mul, exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (L.decoder_norm _) _)


variable [NeZero r]

lemma abs_probe {w : ℝ} {t : P.Label} (hw : 0 ≤ w)
    (hz : ∀ i, |(L.point t i : ℝ)| ≤ exp w)
    (b : β) (u : L.Row he) (c : Col P β r) :
    |(L.probe he t b u c : ℝ)| ≤ exp ((w+3) * ((P.k:ℝ)+1) * P.T) := by
  rcases u with ⟨b',u⟩
  rw [← Int.norm_eq_abs,L.probe_apply]
  split
  case isFalse => rw [norm_zero]; exact (exp_pos _).le
  case isTrue hb =>
    change b' = b at hb
    subst b'
    have hbound := (L.plan he).degH_add_L P.T (order P) b
    rw [mul_assoc (w+3)]
    refine (norm_coeff_le ..).trans
      (norm_translate hw (fun i => (hz i).trans (le_add_of_nonneg_right zero_le_one)) _ ?_ ?_)
    · refine (norm_mul_le ..).trans ?_
      rw [norm_monomial, norm_one, mul_one]
      refine (L.norm_h he b).trans (exp_le_exp.mpr ?_)
      exact_mod_cast (Nat.le_add_right ..).trans hbound.le
    · exact_mod_cast (totalDegree_mul ..).trans
        ((Nat.add_le_add (L.degree_h he b) ((totalDegree_monomial_le ..).trans u.le)).trans
          hbound.le)

lemma target_bound (b : β) (u : L.Row he) (c : Col P β r) :
    |(L.probe he none b u c : ℝ)| ≤ exp ((1 + 10 / P.s) * (P.T * P.H)) := by
  refine (L.abs_probe he (by have := Limits.one_digit P; positivity) L.at_target b u c).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (P.T:ℝ) P.H,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Limits.target P) (Nat.cast_nonneg _)

lemma height_bound (t : P.Label) (b : β) (u : L.Row he) (c : Col P β r) :
    |(L.probe he t b u c : ℝ)| ≤ exp (3 * P.height t) := by
  cases t with
  | none =>
    refine (L.target_bound he b u c).trans (exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (Limits.target_upper P) (P.height_pos none).le
  | some ℓ =>
    refine (L.abs_probe he (by have := P.X_pos; positivity) (L.at_label ℓ) b u c).trans
      (exp_le_exp.mpr ?_)
    rw [Params.height,mul_comm (P.T:ℝ) (P.X^995),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Limits.large_small P) (Nat.cast_nonneg _)

end Labels

end Erdos451.Rates
