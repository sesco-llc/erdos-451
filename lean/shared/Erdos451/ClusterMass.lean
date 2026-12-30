module

public import Erdos451.Interface
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Counting distinct marked primes

A common divisor may erase some numerator factors when a fraction is
reduced. Its logarithmic mass is charged to the corresponding height.
The other primes are counted once across all coordinate numerators.
-/

noncomputable section

namespace Erdos451.Cluster

variable {ι : Type}

theorem logNat_nonneg (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
  rcases p.eq_zero_or_pos with h | h
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from h))

theorem mass_mono {s t : Finset ℕ} (h : s ⊆ t) : logMass s ≤ logMass t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun p _ _ => logNat_nonneg p

theorem mass_nonneg (s : Finset ℕ) : 0 ≤ logMass s :=
  Finset.sum_nonneg fun p _ => logNat_nonneg p

theorem mass_union (s t : Finset ℕ) : logMass (s ∪ t) ≤ logMass s + logMass t := by
  have h : logMass (s ∪ t) + logMass (s ∩ t) = logMass s + logMass t :=
    Finset.sum_union_inter
  exact h ▸ le_add_of_nonneg_right (mass_nonneg _)

theorem mass_biUnion (s : Finset ι) (g : ι → Finset ℕ) :
    logMass (s.biUnion g) ≤ ∑ i ∈ s, logMass (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logMass]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (mass_union _ _).trans (add_le_add_right ih _)

theorem mass_prod {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    logMass s = Real.log ((∏ p ∈ s, p : ℕ) : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  · rfl
  exact fun p hp => Nat.cast_ne_zero.mpr (hs p hp).ne_zero

theorem mass_factors (n : ℕ) : logMass n.primeFactors ≤ Real.log (n : ℝ) := by
  rcases n.eq_zero_or_pos with h | h
  · simp [h, logMass]
  rw [mass_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun _ hp => Nat.pos_of_mem_primeFactors hp)
  exact_mod_cast Nat.le_of_dvd h (Nat.prod_primeFactors_dvd n)

def markCost (A : Finset ℚ) : ℝ :=
  ∑ a ∈ A, Real.log ((a.den + a.num.natAbs : ℕ) : ℝ)

def finitePrimes (A : Finset ℚ) (q : ℚ) : Finset ℕ :=
  A.biUnion fun a => markFactors a q

private theorem markCost_one (a q : ℚ) :
    logMass (markFactors a q) ≤
      Real.log ((a.den + a.num.natAbs : ℕ) : ℝ) + qHeight q := by
  let m := (q.num * (a.den : ℤ) - a.num * (q.den : ℤ)).natAbs
  let t := max q.num.natAbs q.den
  have ht : m ≤ (a.den + a.num.natAbs) * t := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast, add_mul]
    rw [mul_comm q.num.natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
      (Nat.mul_le_mul_left _ (le_max_right _ _))
  refine (mass_factors m).trans ?_
  unfold qHeight
  have ha : 0 < a.den + a.num.natAbs := Nat.add_pos_left a.den_pos _
  have hq : 0 < max q.num.natAbs q.den := q.den_pos.trans_le (le_max_right _ _)
  rw [← Real.log_mul (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hq.ne'),
    ← Nat.cast_mul]
  rcases m.eq_zero_or_pos with hm | hm
  · rw [hm, Nat.cast_zero, Real.log_zero]
    exact logNat_nonneg _
  exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast ht)

theorem finite_mass (A : Finset ℚ) (q : ℚ) :
    logMass (finitePrimes A q) ≤ markCost A + (A.card : ℝ) * qHeight q := by
  refine (mass_biUnion A (fun a => markFactors a q)).trans ?_
  have h := Finset.sum_le_sum (s := A) (fun a _ => markCost_one a q)
  simpa [Finset.sum_add_distrib, markCost] using h

variable [Fintype ι]

theorem marked_mass (A : Finset ℚ) (z : ι → ℚ) (D : ℕ) (t : Finset ℕ)
    (hd : ∀ i, (z i).den.primeFactors ⊆ D.primeFactors)
    (ht : ∀ i, t ⊆ finitePrimes A (z i)) :
    logMass (markedPrimes A z) ≤
      Real.log (D : ℝ) + (A.card : ℝ) * (∑ i, qHeight (z i)) +
        (Fintype.card ι : ℝ) * markCost A - ((Fintype.card ι : ℝ) - 1) * logMass t := by
  let g := fun i => finitePrimes A (z i) \ t
  have sub : markedPrimes A z ⊆ D.primeFactors ∪ (t ∪ Finset.univ.biUnion g) := by
    intro p hp
    obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hp
    rcases Finset.mem_union.mp h with h | h
    · exact Finset.mem_union_left _ (hd i h)
    apply Finset.mem_union_right
    by_cases hm : p ∈ t
    · exact Finset.mem_union_left _ hm
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_sdiff.mpr ⟨h, hm⟩⟩)
  have hg (i : ι) : logMass (g i) ≤
      markCost A + (A.card : ℝ) * qHeight (z i) - logMass t := by
    have he : logMass (g i) = logMass (finitePrimes A (z i)) - logMass t :=
      Finset.sum_sdiff_eq_sub (ht i)
    rw [he]
    exact sub_le_sub (finite_mass A (z i)) le_rfl
  refine (mass_mono sub).trans ((mass_union _ _).trans ?_)
  refine (add_le_add (mass_factors D) ((mass_union _ _).trans
    (add_le_add le_rfl ((mass_biUnion _ g).trans
      (Finset.sum_le_sum (fun i _ => hg i)))))).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

end Erdos451.Cluster

