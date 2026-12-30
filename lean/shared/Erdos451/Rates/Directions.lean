module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic

/-!
# Indexing all short directions

The all-zero list is mapped to the first basis vector. Indices giving
the same direction are allowed and keep the exact power count.
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates

abbrev Directions (B r : ℕ) := Fin r → Fin (2*B+1)

theorem card_directions (B r : ℕ) : Fintype.card (Directions B r) = (2*B+1)^r := by
  simp [Directions]

def rawProfile {B r : ℕ} (b : Directions B r) : Fin r → ℤ :=
  fun i => ((b i).val : ℤ) - B

def profile (B r : ℕ) (_hB : 1 ≤ B) (_hr : 2 ≤ r) (b : Directions B r) :
    Fin r → ℤ :=
  if rawProfile b = 0 then fun i => if i.val = 0 then 1 else 0 else rawProfile b

theorem profile_le (B r : ℕ) (hB : 1 ≤ B) (hr : 2 ≤ r)
    (b : Directions B r) (i : Fin r) :
    (profile B r hB hr b i).natAbs ≤ B := by
  unfold profile
  split
  · dsimp only
    split <;> omega
  · unfold rawProfile
    have := (b i).isLt
    omega

theorem exists_pivot (B r : ℕ) (hB : 1 ≤ B) (hr : 2 ≤ r)
    (b : Directions B r) : ∃ i, profile B r hB hr b i ≠ 0 := by
  by_cases h : rawProfile b = 0
  · exact ⟨⟨0,by omega⟩, by simp [profile,h]⟩
  · by_contra! hz
    apply h
    funext i
    simpa [profile,h] using hz i

def pivot (B r : ℕ) (hB : 1 ≤ B) (hr : 2 ≤ r) (b : Directions B r) : Fin r :=
  Classical.choose (exists_pivot B r hB hr b)

theorem pivot_ne (B r : ℕ) (hB : 1 ≤ B) (hr : 2 ≤ r) (b : Directions B r) :
    profile B r hB hr b (pivot B r hB hr b) ≠ 0 :=
  Classical.choose_spec (exists_pivot B r hB hr b)

theorem profile_cover (B r : ℕ) (hB : 1 ≤ B) (hr : 2 ≤ r)
    (h : Fin r → ℤ) (hne : h ≠ 0) (hle : ∀ i, (h i).natAbs ≤ B) :
    ∃ b, profile B r hB hr b = h := by
  let b : Directions B r := fun i =>
    ⟨(h i + B).toNat, by have := hle i; omega⟩
  have he : rawProfile b = h := by
    funext i
    have := hle i
    dsimp [rawProfile, b]
    omega
  exact ⟨b, by simp [profile, he, hne]⟩

end Erdos451.Rates
