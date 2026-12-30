module

public import Erdos451.Rates.Schedule
public import OAI.NumberTheory.ABC.Witt.Basic
import Mathlib.Tactic.Ring

/-!
# Normal coordinates at an integral projective point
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

open scoped Matrix

variable {α R : Type} [Fintype α] [DecidableEq α] [CommRing R]

/-- One tangent coordinate and the primitive two-term tests in all
normal coordinates. The tuple a need not be primitive. -/
def normal (a : α → R) (j : α) (x : α → R) (i : α) : R :=
  if i = j then x i else a j * x i - a i * x j

private def frameMatrix (a : α → R) (j : α) : Matrix α α R :=
  Matrix.of fun i k =>
    (if i = k then if i = j then 1 else a j else 0) -
    (if j = k then if i = j then 0 else a i else 0)

private def inverseMatrix (a : α → R) (j : α) (u : R) : Matrix α α R :=
  Matrix.of fun i k =>
    (if i = k then if i = j then 1 else u else 0) +
    (if j = k then if i = j then 0 else u * a i else 0)

private lemma frame_eval (a : α → R) (j : α) (x : α → R) :
    frameMatrix a j *ᵥ x = normal a j x := by
  funext i
  simp [frameMatrix,normal,Matrix.mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib,ite_mul]
  split <;> simp

private lemma inverse_eval (a : α → R) (j : α) (u : R) (x : α → R) (i : α) :
    (inverseMatrix a j u *ᵥ x) i =
      if i = j then x i else u * (x i + a i * x j) := by
  simp [inverseMatrix,Matrix.mulVec,dotProduct,add_mul,Finset.sum_add_distrib,ite_mul]
  split <;> ring

/-- In a residue field or Witt ring, any unit pivot suffices. -/
lemma normal_frame (a : α → R) (j : α) (h : IsUnit (a j)) :
    ∃ M : (Matrix α α R)ˣ, ∀ x, M.val *ᵥ normal a j x = x := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp h
  have left (x : α → R) : inverseMatrix a j u *ᵥ normal a j x = x := by
    funext i
    rw [inverse_eval,normal]
    by_cases hj : i = j
    · simp [hj]
    simp [normal,hj]
    rw [← mul_assoc,mul_comm u,hu,one_mul]
  have right (x : α → R) : normal a j (inverseMatrix a j u *ᵥ x) = x := by
    funext i
    simp only [normal,inverse_eval]
    by_cases hj : i = j
    · simp [hj]
    simp [hj,← mul_assoc,hu]
  refine ⟨⟨inverseMatrix a j u, frameMatrix a j, ?_, ?_⟩,left⟩
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,frame_eval,left,Matrix.one_mulVec]
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec,frame_eval,right,Matrix.one_mulVec]

end Erdos451.Rates

