module

public import Erdos451.Original
public import Erdos451

@[expose] public section

namespace Erdos451

/-- The subexponential upper bound for the starting point used in §3 of the 1979 paper. -/
theorem original_upper_bound :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ m : ℕ, IsLeast {u | Original k u} m ∧ (m : ℝ) < Real.exp (ε * (k : ℝ)) := by
  intro ε hε
  obtain ⟨K, hK⟩ := erdos_451.upper_bound ε hε
  refine ⟨K, fun k hk => ⟨_, (original_minimum k).1, ?_⟩⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le _ _)) (hK k hk)

end Erdos451

#print axioms Erdos451.original_iff
#print axioms Erdos451.original_minimum
#print axioms Erdos451.original_upper_bound
