module

public import Erdos451.Rates.Schedule
public import Erdos451.Rates.Directions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Logarithmic weight and a summable measure on directions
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

variable {r : ℕ}

def expense (v : Fin r → ℤ) : ℝ :=
  ∑ i, log (1 + ((v i).natAbs : ℝ))

def loss (v : Fin r → ℤ) : ℝ := 528 * (r:ℝ) + 24 * expense v

lemma expense_nonneg (v : Fin r → ℤ) : 0 ≤ expense v := by
  exact Finset.sum_nonneg fun _ _ => log_nonneg (le_add_of_nonneg_right (by positivity))

lemma loss_nonneg (v : Fin r → ℤ) : 0 ≤ loss v := by
  have := expense_nonneg v
  unfold loss
  positivity

private lemma tail_le (n : ℕ) :
    ∑ i : Fin n, exp (-2 * log (1 + (i.val:ℝ))) ≤ 2 := by
  let g : ℕ → ℝ := fun i => 1 / (1 + (i:ℝ))
  let f : ℕ → ℝ := fun i => exp (-2 * log (1 + (i:ℝ)))
  have h (i : ℕ) : f i ≤ 2 * (g i - g (i+1)) := by
    unfold f g
    rw [neg_mul, exp_neg, two_mul, exp_add, exp_log (by positivity : 0 < 1 + (i:ℝ))]
    push_cast
    field_simp
    linarith only [(Nat.cast_nonneg (α:=ℝ) i)]
  change ∑ i : Fin n, f i ≤ 2
  rw [Fin.sum_univ_eq_sum_range]
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  have hgn : 0 ≤ g n := by unfold g; positivity
  have hg0 : g 0 = 1 := by simp [g]
  linarith only [hgn,hg0]

private lemma digit_le (B : ℕ) :
    ∑ j : Fin (2*B+1), exp (-2 * log (1 + (((j.val:ℤ)-B).natAbs:ℝ))) ≤ 4 := by
  let u (j : Fin (2*B+1)) : Bool × Fin (B+1) :=
    (decide (j.val < B),⟨((j.val:ℤ)-B).natAbs, by omega⟩)
  let g (a : Bool × Fin (B+1)) : ℝ := exp (-2 * log (1 + (a.2.val:ℝ)))
  have hu : Function.Injective u := by
    intro i j h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun x => x.2.val) h
    simp only [u] at h₁ h₂
    apply Fin.ext
    by_cases hi : i.val < B <;> by_cases hj : j.val < B <;>
      simp [hi,hj] at h₁ <;> omega
  calc
    _ = ∑ a ∈ Finset.univ.image u, g a := (Finset.sum_image hu.injOn).symm
    _ ≤ ∑ a, g a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => (exp_pos _).le)
    _ ≤ 4 := by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_le_sum (g:=fun _ => (2:ℝ)) (fun _ _ => tail_le _)).trans ?_
      norm_num

lemma direction_sum (B r : ℕ) (hB : 1 ≤ B) (hr : 2 ≤ r) :
    (∑ b, exp (-2 * expense (profile B r hB hr b))) ≤ (4:ℝ)^r := by
  let g : Fin r → Fin (2*B+1) → ℝ := fun _ j =>
    exp (-2 * log (1 + (((j.val:ℤ)-B).natAbs:ℝ)))
  calc
    _ ≤ ∑ b : Directions B r, ∏ i, g i (b i) := by
      refine Finset.sum_le_sum (fun b _ => ?_)
      have hh : expense (rawProfile b) ≤ expense (profile B r hB hr b) := by
        unfold profile
        split
        · rename_i h
          rw [h]
          simpa [expense] using expense_nonneg (fun i : Fin r => if i.val = 0 then 1 else 0)
        · exact le_rfl
      apply (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hh (by norm_num : (-2:ℝ) ≤ 0))).trans
      unfold expense
      rw [Finset.mul_sum,exp_sum]
      exact le_rfl
    _ = ∏ i, ∑ j, g i j := (Fintype.prod_sum g).symm
    _ ≤ ∏ _ : Fin r, (4:ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (exp_pos _).le)
        (fun _ _ => digit_le _)
    _ = _ := by simp

end Erdos451.Rates
