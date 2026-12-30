module

public import Erdos451.Reduction
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

@[expose] public section

/-!
# The upper bound in Erdős problem 451

See FormalConjectures/ErdosProblems/451.lean, lines 277–286. The definitions are
the benchmark definitions. The proof uses the joint radical bound proved
in openai/math at d8a83e95f2784780115951f4e26343f0de305676.
-/

namespace Erdos451

open OAI.NumberTheory.Vojta.Unbounded.LinearForms

/-- Every positive exponential rate eventually bounds the least admissible n. -/
theorem erdos_451.upper_bound :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (least k : ℝ) < Real.exp (ε * (k : ℝ)) := by
  exact upper_of_joint jointRadicalBound

/-- Avoidance stated directly, with no use of the name of the minimum. -/
theorem erdos_451.existence :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ n : ℕ, 2 * k < n ∧ (n : ℝ) < Real.exp (ε * (k : ℝ)) ∧
        ∀ p : ℕ, p.Prime → k < p → p < 2 * k →
          ¬ p ∣ ∏ i ∈ Finset.Icc 1 k, (n - i) := by
  intro ε hε
  obtain ⟨K, hK⟩ := erdos_451.upper_bound ε hε
  refine ⟨K, fun k hk => ⟨least k, two_mul_lt_least k, hK k hk, ?_⟩⟩
  exact ((admissible_iff_source k _).mp (least_admissible k)).2

/-- The same conclusion in little-o notation. -/
theorem erdos_451.log_least :
    (fun k : ℕ => Real.log (least k : ℝ)) =o[Filter.atTop] (fun k : ℕ => (k : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := erdos_451.upper_bound ε hε
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  have hpos : 0 < least k := lt_of_le_of_lt (Nat.zero_le _) (two_mul_lt_least k)
  have hone : (1 : ℝ) ≤ least k := by exact_mod_cast hpos
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hone),
    abs_of_nonneg (show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
  exact ((Real.log_lt_iff_lt_exp (zero_lt_one.trans_le hone)).mpr (hK k hk)).le

end Erdos451
