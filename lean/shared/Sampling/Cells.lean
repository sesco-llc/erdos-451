module

public import Sampling.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A bound on the combined number of exceptional positions
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Sampling

open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial Real

variable {α : Type} [Fintype α] [DecidableEq α] {m p R : ℕ}

abbrev Labels (α : Type) [Fintype α] (m R : ℕ) :=
  α → Fin (lengthBound (Fintype.card α) (ceilOdd m) R)

open Classical in
def badCells (p R : ℕ) (g : Finset (Exps α m)) (i : α) (L : ℝ) :
    Finset (Exps α m × Labels α m R) :=
  (g ×ˢ Finset.univ).filter fun a =>
    ¬ regular p R L a.1 ∧
      baseOutside i a.2 ≤ (34 * (Fintype.card α:ℝ) + ceilOdd m) * R +
        dev p (center m R) a.1

lemma exponential_test {x y A L : ℝ} (hR : 0 < R) (hx : L * R < x)
    (hy : y ≤ A * R + x) :
    1 ≤ exp (A/4 - L/4) * (exp (x / (2 * R)) * exp (-y / (4 * R))) := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  rw [← exp_add, ← exp_add, one_le_exp_iff]
  field_simp
  linarith

lemma cells_weight (g : Finset (Exps α m)) (i : α) (L : ℝ) (hR : 0 < R) :
    ((badCells p R g i L).card : ℝ) ≤
      exp ((34 * (Fintype.card α:ℝ) + ceilOdd m) / 4 - L / 4) *
      ((∑ e ∈ g, exp (dev p (center m R) e / (2 * R))) *
       (∑ u : Labels α m R, exp (- baseOutside i u / (4 * R)))) := by
  classical
  let f := fun a : Exps α m × Labels α m R =>
    exp ((34 * (Fintype.card α:ℝ) + ceilOdd m) / 4 - L / 4) *
      (exp (dev p (center m R) a.1 / (2 * R)) * exp (- baseOutside i a.2 / (4 * R)))
  have sub : badCells p R g i L ⊆ g ×ˢ Finset.univ := Finset.filter_subset _ _
  calc
    _ = ∑ _ ∈ badCells p R g i L, (1:ℝ) := by simp
    _ ≤ ∑ a ∈ badCells p R g i L, f a := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨_,hx,hy⟩ := Finset.mem_filter.mp ha
      exact exponential_test hR (lt_of_not_ge hx) hy
    _ ≤ ∑ a ∈ g ×ˢ Finset.univ, f a :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold f; positivity)
    _ = _ := by
      rw [Finset.sum_product]
      simp only [f, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]

lemma cells_bound (g : Finset (Exps α m)) (i : α) (L : ℝ) (hR : 0 < R)
    (hn : 2 ≤ Fintype.card α)
    (ht : ∑ e ∈ g, exp (dev p (center m R) e / (2 * R)) <
      g.card * exp (8 * Fintype.card α)) :
    ((badCells p R g i L).card : ℝ) ≤
      g.card * (R:ℝ)^Fintype.card α *
        exp (30 * (Fintype.card α:ℝ) + 4 * ceilOdd m - L / 4) := by
  have hn' : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast hn
  apply (cells_weight g i L hR).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul ht.le (bases_product i (ceilOdd m) hR)
    (by positivity) (by positivity)) (by positivity)).trans
  let x := (34 * (Fintype.card α:ℝ) + ceilOdd m) / 4 - L / 4
  let y := 8 * (Fintype.card α:ℝ)
  let z := 4 * (Fintype.card α:ℝ) + ceilOdd m + 7
  calc
    _ = g.card * (R:ℝ)^Fintype.card α * exp (x+y+z) := by
      rw [exp_add (x+y), exp_add x]
      dsimp [x,y,z]
      ring
    _ ≤ _ := by
      gcongr
      dsimp [x,y,z]
      linarith [show (0:ℝ) ≤ ceilOdd m by positivity]

lemma combined_bound {β : Type} [Fintype β] (i : β → α) (L : β → ℝ)
    {g : Finset (Exps α m)} (hR : 0 < R) (hn : 2 ≤ Fintype.card α)
    (ht : ∑ e ∈ g, exp (dev p (center m R) e / (2 * R)) <
      g.card * exp (8 * Fintype.card α))
    (hL : (∑ b, exp (32 * (Fintype.card α:ℝ) + 4 * ceilOdd m - L b / 4)) < 1/2)
    {a : ℕ} (ha : (g.card:ℝ) / 2 < a) :
    Fintype.card ((Σ b : β, ↥(badCells p R g (i b) (L b))) × Bool) <
      a * R ^ Fintype.card α := by
  classical
  let r := Fintype.card α
  have hr : (2:ℝ) ≤ r := by exact_mod_cast hn
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  calc
    _ ≤ (g.card:ℝ) * (R:ℝ)^r *
        ∑ b, exp (32 * (r:ℝ) + 4 * ceilOdd m - L b / 4) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      apply (mul_le_mul_of_nonneg_right
        (cells_bound g (i b) (L b) hR hn ht) (by norm_num : (0:ℝ) ≤ 2)).trans
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      apply (mul_le_mul_of_nonneg_left two_le_exp_one (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]
      dsimp [r] at *
      linarith
    _ ≤ g.card * (R:ℝ)^r * (1/2) := mul_le_mul_of_nonneg_left hL.le (by positivity)
    _ = g.card / 2 * (R:ℝ)^r := by ring
    _ < _ := mul_lt_mul_of_pos_right ha (by positivity)

end Erdos451.Rates.Sampling

