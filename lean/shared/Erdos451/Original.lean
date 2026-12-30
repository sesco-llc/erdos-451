module

public import Erdos451.Problem

@[expose] public section

/-!
# The starting point in Erdős (1979), §3, p. 78

The original product runs forwards from m + 1. The benchmark product runs
backwards from n - 1. The two minima differ by exactly k + 1.
-/

namespace Erdos451

/-- The original condition on the integer preceding the block. -/
def Original (k m : ℕ) : Prop :=
  k ≤ m ∧ ∀ p ∈ primeWindow k, ¬ p ∣ ∏ i ∈ Finset.Icc 1 k, (m + i)

theorem original_iff (k m : ℕ) :
    Original k m ↔ Admissible k (m + k + 1) := by
  unfold Original Admissible
  refine and_congr (by omega) ?_
  refine forall_congr' fun p => forall_congr' fun hp => not_congr ?_
  have pp := (mem_primeWindow.mp hp).2.2
  rw [prime_dvd_block_iff pp, (Nat.prime_iff.mp pp).dvd_finsetProd_iff]
  constructor
  · rintro ⟨i, hi, hd⟩
    have := Finset.mem_Icc.mp hi
    refine ⟨k+1-i, Finset.mem_Icc.mpr (by omega), ?_⟩
    rwa [show m+k+1-(k+1-i) = m+i by omega]
  · rintro ⟨i, hi, hd⟩
    have := Finset.mem_Icc.mp hi
    refine ⟨k+1-i, Finset.mem_Icc.mpr (by omega), ?_⟩
    rwa [show m+(k+1-i) = m+k+1-i by omega]

/-- The translation also preserves minimality, including at small lengths. -/
theorem original_minimum (k : ℕ) :
    IsLeast {m | Original k m} (least k - (k+1)) ∧
    least k - (k+1) + k + 1 = least k := by
  have hl := two_mul_lt_least k
  have eq : least k - (k+1) + k + 1 = least k := by omega
  refine ⟨⟨(original_iff k _).mpr (eq.symm ▸ least_admissible k), ?_⟩, eq⟩
  intro m hm
  have := least_le ((original_iff k m).mp hm)
  omega

end Erdos451
