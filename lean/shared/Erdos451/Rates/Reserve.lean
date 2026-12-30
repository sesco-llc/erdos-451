module

public import Erdos451.Rates.Weights
public import Rates451.AxisExtract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Passing from Gibbs concentration to the direction quotas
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

open Sampling

variable {r m E : ℕ} {β : Type} [Fintype β]

def allowance (m : ℕ) (v : Fin r → ℤ) : ℝ :=
  160*(r:ℝ) + 16*ceilOdd m + 8*expense v

lemma allowance_pos (v : Fin r → ℤ) :
    34*(r:ℝ) + 2*ceilOdd m ≤ allowance m v := by
  unfold allowance
  linarith only [expense_nonneg v, Nat.cast_nonneg (α:=ℝ) r,
    Nat.cast_nonneg (α:=ℝ) (ceilOdd m)]

lemma allowance_sum (a : β → Fin r → ℤ) (hr : 2 ≤ r)
    (ha : ∑ b, exp (-2*expense (a b)) ≤ (4:ℝ)^r) :
    (∑ b : β × Fin r,
      exp (32*(r:ℝ) + 4*ceilOdd m - allowance m (a b.1)/4)) < 1/2 := by
  have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  have h₀ : (4:ℝ)^r ≤ exp (4*(r:ℝ)) := by
    rw [mul_comm, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) ((show (4:ℝ) ≤ 4+1 by norm_num).trans
      (add_one_le_exp _)) _
  have h₁ : (r:ℝ) ≤ exp r := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have h₂ : exp (-3 * (r:ℝ)) < 1/2 := by
    rw [neg_mul,exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num)
      ((show (2:ℝ) < 3*r+1 by linarith only [hr']).trans_le (add_one_le_exp _))
  calc
    _ = (r:ℝ) * (exp (-8*r) * ∑ b, exp (-2*expense (a b))) := by
      rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← exp_add]
      unfold allowance
      ring_nf
    _ ≤ exp r * (exp (-8*r) * exp (4*(r:ℝ))) := by gcongr; exact ha.trans h₀
    _ = exp (-3 * (r:ℝ)) := by rw [← exp_add,← exp_add]; congr 1; ring
    _ < _ := h₂

lemma pattern_eq {α : Type} [Fintype α] [DecidableEq α] {u : α → ℕ}
    (h : Axis.Pattern E u) : ∃ j : α, u = fun i => if i = j then 0 else 1 := by
  obtain ⟨_,h1,h2⟩ := h
  let S := Finset.univ.filter fun i => u i = 0
  have he : S.card + ∑ i, u i = card α := by
    unfold S
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : α, 1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have := h1 i
        split <;> omega
      _ = _ := by simp
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  refine ⟨j,?_⟩
  funext i
  have hi : u i = 0 ↔ i = j := by
    have hx : i ∈ S ↔ u i = 0 := by simp [S]
    rw [hj,Finset.mem_singleton] at hx
    exact hx.symm
  have := h1 i
  split
  · exact hi.mpr ‹_›
  · have : u i ≠ 0 := mt hi.mp ‹_›
    have := h1 i
    omega

end Erdos451.Rates
