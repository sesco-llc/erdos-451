module

public import Erdos451.MarksRadical
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

/-!
# The joint radical estimate for arbitrary rational marks

Starting with the marks zero and one, pull the estimate back along a
sequence of polynomial maps. Every step accounts for all its ramification
using marked factors. The remaining factors cost exactly the degree needed
to retain the coefficient M − 1 for M marks.
-/

noncomputable section
namespace Erdos451
namespace Marks
open MvPolynomial

variable {ι : Type}

private def coordinate (i : ι) (P : Polynomial ℚ) : MvPolynomial ι ℚ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff j) * X i ^ j

private lemma eval_coordinate (i : ι) (P : Polynomial ℚ) (z : ι → ℚ) :
    eval z (coordinate i P) = P.eval (z i) := by
  simp only [coordinate, map_sum, map_mul, map_pow, eval_C, eval_X,
    Polynomial.eval_eq_sum_range]

private lemma substitute (P : Polynomial ℚ) (F : MvPolynomial ι ℚ) :
    ∃ G : MvPolynomial ι ℚ, ∀ z : ι → ℚ, eval z G = eval (fun i ↦ P.eval (z i)) F := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨C c, fun z ↦ by simp⟩
  | add F G hf hg =>
    obtain ⟨A, ha⟩ := hf
    obtain ⟨B, hb⟩ := hg
    exact ⟨A+B, fun z ↦ by rw [map_add, map_add, ha, hb]⟩
  | mul_X F i hf =>
    obtain ⟨A, ha⟩ := hf
    exact ⟨A * coordinate i P, fun z ↦ by
      rw [map_mul, map_mul, ha, eval_coordinate, eval_X]⟩

private lemma infinite_values (P : Polynomial ℚ) (hp : P.natDegree ≠ 0) :
    (Set.range fun z : ℚ ↦ P.eval z).Infinite := by
  intro h
  have hne : (∏ t ∈ h.toFinset, (P - Polynomial.C t)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ sub_ne_zero_of_degree hp b
  apply hne
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_prod, Polynomial.eval_zero]
  exact Finset.prod_eq_zero (h.mem_toFinset.mpr ⟨x, rfl⟩) (by simp)

private lemma avoid [Fintype ι] (B : Finset ℚ) (F : MvPolynomial ι ℚ) (hf : F ≠ 0)
    (P : Polynomial ℚ) (hp : P.natDegree ≠ 0) :
    ∃ G : MvPolynomial ι ℚ, G ≠ 0 ∧ ∀ z : ι → ℚ, eval z G ≠ 0 →
      eval (fun i ↦ P.eval (z i)) F ≠ 0 ∧ ∀ i, P.eval (z i) ∉ B := by
  let H := F * ∏ i : ι, ∏ b ∈ B, (X i - C b)
  have hH : H ≠ 0 := by
    refine mul_ne_zero hf (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun b _ ↦ ?_)
    intro he
    have hz := congrArg (eval (fun _ : ι ↦ b+1)) he
    simp at hz
  obtain ⟨G, hg⟩ := substitute P H
  refine ⟨G, ?_, fun z h ↦ ?_⟩
  · intro h
    apply hH
    apply MvPolynomial.funext_set (fun _ ↦ Set.range fun z : ℚ ↦ P.eval z)
      (fun _ ↦ infinite_values P hp)
    intro y hy
    have hh : ∀ i, ∃ z : ℚ, P.eval z = y i := fun i ↦ hy i (Set.mem_univ i)
    choose z hz using hh
    have he : (fun i ↦ P.eval (z i)) = y := funext hz
    rw [← he, ← hg, h, map_zero, map_zero]
  · rw [hg] at h
    simp only [H, map_mul, map_prod, map_sub, eval_X, eval_C] at h
    refine ⟨left_ne_zero_of_mul h, fun i hi ↦ ?_⟩
    have hn := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) i (Finset.mem_univ i)
    exact Finset.prod_ne_zero_iff.mp hn _ hi (sub_self _)

private lemma lower_sum [Fintype ι] (P : Polynomial ℚ) (hp : P.natDegree ≠ 0) :
    ∃ c : ℝ, ∀ z : ι → ℚ, P.natDegree * (∑ i, qHeight (z i)) ≤
      (∑ i, qHeight (P.eval (z i))) + c := by
  obtain ⟨c, hc⟩ := eval_height_lower P hp
  refine ⟨(Fintype.card ι : ℝ) * c, fun z ↦ ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : ι) _ ↦ hc (z i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  exact h

private lemma transfer {A B : Finset ℚ} (T : Cover A B) (hb : 2 ≤ B.card)
    (h : MarkIneq B ((B.card : ℝ) - 1)) : MarkIneq A ((A.card : ℝ) - 1) := by
  intro ι _ δ hδ
  have hd : (0 : ℝ) < T.P.natDegree := Nat.cast_pos.mpr (Nat.pos_of_ne_zero T.degree_ne)
  let η := min 1 (δ / T.P.natDegree)
  have hη : 0 < η := lt_min zero_lt_one (div_pos hδ hd)
  have hηd : η * T.P.natDegree ≤ δ := (le_div_iff₀ hd).mp (min_le_right _ _)
  let t := (B.card : ℝ) - 1 - η
  have ht : 0 ≤ t := by
    have hb' : (2 : ℝ) ≤ B.card := by exact_mod_cast hb
    have he : η ≤ 1 := min_le_left _ _
    unfold t
    linarith
  obtain ⟨F, c, hf, hj⟩ := h ι η hη
  obtain ⟨G, hg, hgood⟩ := avoid B F hf T.P T.degree_ne
  obtain ⟨c₁, hc₁⟩ := lower_sum (ι := ι) T.P T.degree_ne
  obtain ⟨c₂, hc₂⟩ := mass_pullback T ι
  refine ⟨G, c + c₂ + t * c₁, hg, fun z hz ha ↦ ?_⟩
  obtain ⟨hne, hmarks⟩ := hgood z hz
  have hrad := (hj (fun i ↦ T.P.eval (z i)) hne hmarks).trans
    (add_le_add (hc₂ z ha hmarks) le_rfl)
  have hdeg : (T.E.natDegree : ℝ) + A.card + T.P.natDegree =
      (B.card : ℝ) * T.P.natDegree + 1 := by exact_mod_cast T.count
  have hcoeff : (A.card : ℝ) - 1 - δ ≤ t * T.P.natDegree - T.E.natDegree := by
    unfold t
    linarith
  have hsum : 0 ≤ ∑ i, qHeight (z i) := Finset.sum_nonneg fun i _ ↦ qHeight_nonneg _
  refine (mul_le_mul_of_nonneg_right hcoeff hsum).trans ?_
  have hlower := mul_le_mul_of_nonneg_left (hc₁ z) ht
  change t * (∑ i, qHeight (T.P.eval (z i))) ≤ _ at hrad
  linarith only [hlower, hrad]

private lemma by_card (h : JointBound) (n : ℕ) :
    ∀ A : Finset ℚ, A.card = n → 2 ≤ A.card → MarkIneq A ((A.card : ℝ) - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A he ha
    rcases eq_or_lt_of_le ha with heq|hlt
    · obtain ⟨T⟩ := pair_cover heq.symm
      have hb : ({0, 1} : Finset ℚ).card = 2 := by simp
      refine transfer T hb.ge ?_
      rw [hb]
      norm_num
      exact h
    · obtain ⟨B, hB, hlt', ⟨T⟩⟩ := shrink_cover hlt
      exact transfer T hB (ih B.card (hlt'.trans_eq he) B rfl hB)

end Marks

/-- The joint estimate at zero, one and infinity gives the joint estimate
at any finite set of rational marks and infinity. -/
theorem markedBound (h : JointBound) : MarkedBound :=
  fun A ha ↦ Marks.by_card h A.card A rfl ha

end Erdos451
