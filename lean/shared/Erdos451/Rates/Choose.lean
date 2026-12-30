module

public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Choosing a tuple with all short pair relations excluded

The same grid argument works on prescribed congruence classes at an
auxiliary prime. The exceptional polynomial can depend on the prime.
-/

@[expose] public section
noncomputable section
open MvPolynomial Finset

namespace Erdos451.Rates

variable {ι : Type} [Fintype ι]

/-- Every side of the integer grid has more entries than the total degree. -/
theorem grid_point {F : MvPolynomial ι ℚ} (hf : F ≠ 0)
    (S : ι → Finset ℤ) (hs : ∀ i, F.totalDegree < (S i).card) :
    ∃ x : ι → ℤ, (∀ i, x i ∈ S i) ∧ eval (fun i => (x i : ℚ)) F ≠ 0 := by
  classical
  let T := fun i => (S i).image (fun n : ℤ => (n : ℚ))
  have hc (i) : (T i).card = (S i).card :=
    Finset.card_image_of_injective _ Int.cast_injective
  by_contra! h
  apply hf
  refine F.eq_zero_of_eval_zero_at_prod_finset T (fun i => ?_) ?_
  · exact (F.degreeOf_le_totalDegree i).trans_lt ((hc i).symm ▸ hs i)
  intro y hy
  choose x hx hx' using fun i => Finset.mem_image.mp (hy i)
  rw [← show (fun i => (x i : ℚ)) = y from funext hx']
  exact h x hx

omit [Fintype ι] in
/-- Distinct coordinate indices and a nonzero short pair define a proper
linear equation over the rationals. -/
private theorem pair_nonzero (i j : ι) (h : i ≠ j) {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) :
    (C (a : ℚ) * X i - C (b : ℚ) * X j : MvPolynomial ι ℚ) ≠ 0 := by
  classical
  intro he
  rcases hne with ha|hb
  · have hh := congrArg (eval (fun k => if i = k then 1 else 0)) he
    simp [h, ha] at hh
  · have hh := congrArg (eval (fun k => if j = k then 1 else 0)) he
    simp [Ne.symm h, hb] at hh

/-- An integral tuple avoids the specified exceptional hypersurface and
every nontrivial short relation supported on two distinct coordinates. -/
theorem choose_point {F : MvPolynomial ι ℚ} (hf : F ≠ 0)
    {m : ℕ} {S : ι → Finset ℤ} (hs : ∀ i,
      F.totalDegree + (Fintype.card ι)^2 * (2*m+1)^2 < (S i).card) :
    ∃ x : ι → ℤ, (∀ i, x i ∈ S i) ∧ eval (fun i => (x i : ℚ)) F ≠ 0 ∧
      ∀ i j, i ≠ j → ∀ a b : ℤ, a.natAbs ≤ m → b.natAbs ≤ m →
        (a ≠ 0 ∨ b ≠ 0) → a * x i - b * x j ≠ 0 := by
  classical
  let D := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let L := ((univ : Finset (ι × ι)) ×ˢ (D ×ˢ D)).filter
    (fun t => t.1.1 ≠ t.1.2 ∧ (t.2.1 ≠ 0 ∨ t.2.2 ≠ 0))
  let A := fun t : (ι × ι) × (ℤ × ℤ) =>
    C (t.2.1 : ℚ) * X t.1.1 - C (t.2.2 : ℚ) * X t.1.2
  have hcard : L.card ≤ (Fintype.card ι)^2 * (2*m+1)^2 := by
    refine (Finset.card_filter_le _ _).trans ?_
    have hD : D.card = 2*m+1 := by rw [Int.card_Icc]; omega
    rw [Finset.card_product, Finset.card_product, hD, card_univ, Fintype.card_prod, sq, sq]
  have hn : (∏ t ∈ L, A t) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht =>
    pair_nonzero _ _ (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2
  have hd (t) : (A t).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simpa only [totalDegree_C, totalDegree_X, zero_add] using totalDegree_mul (C (t.2.1 : ℚ) : MvPolynomial ι ℚ) (X t.1.1)
    · simpa only [totalDegree_C, totalDegree_X, zero_add] using totalDegree_mul (C (t.2.2 : ℚ) : MvPolynomial ι ℚ) (X t.1.2)
  have hD : (∏ t ∈ L, A t).totalDegree ≤ L.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s := L) (fun t _ => hd t)
  obtain ⟨x, hx, he⟩ := grid_point (mul_ne_zero hf hn) S fun i =>
    ((totalDegree_mul _ _).trans (Nat.add_le_add_left (hD.trans hcard) _)).trans_lt (hs i)
  rw [map_mul, map_prod] at he
  refine ⟨x,hx,left_ne_zero_of_mul he,?_⟩
  intro i j hij a b ha hb hab hzero
  have hm : ((i,j),(a,b)) ∈ L := by
    refine mem_filter.mpr ⟨?_, hij,hab⟩
    simp only [mem_product, mem_univ, true_and, D, mem_Icc]
    omega
  have h1 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul he) _ hm
  simp only [A, map_sub, map_mul, eval_C, eval_X] at h1
  exact h1 (by exact_mod_cast hzero)

end Erdos451.Rates
