module

public import Erdos451.Rates.Direction

/-!
# Replacement prime powers

The prime of a replacement may itself occur in the original modulus.
Keep this factor and reduce the remaining unit modulo the desired power.
One extra digit of precision in the tuple then recovers every quotient.
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Arithmetic
open Finset

/-- Cancelling the one possible nonunit factor costs a single power of ℓ. -/
private theorem replace_division {ℓ t d u g : ℕ} (hℓ : ℓ.Prime)
    (hd : d ∣ ℓ) (hu : ℓ.Coprime u) (he : g ≡ u [MOD ℓ^t])
    {q y : ℤ} (hy : q * (↑(g*d) : ℤ) ≡ y [ZMOD (↑(ℓ^(t+1)) : ℤ)])
    (hu' : (u : ℤ) ∣ y) :
    ∃ w : ℤ, w * (↑(u*d) : ℤ) = y ∧ q ≡ w [ZMOD (↑(ℓ^t) : ℤ)] := by
  have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd hℓ.pos).ne'
  have hd' : (d : ℤ) ∣ (ℓ : ℤ) := by exact_mod_cast hd
  have hm : ((ℓ^t : ℕ) : ℤ) * (d : ℤ) ∣ (↑(ℓ^(t+1)) : ℤ) := by
    rw [pow_succ, Nat.cast_mul]
    exact mul_dvd_mul_left _ hd'
  have hy' := hy.of_dvd hm
  rw [Nat.cast_mul, ← mul_assoc] at hy'
  have dy : (d : ℤ) ∣ y := by
    refine Int.modEq_zero_iff_dvd.mp ((hy'.symm.of_dvd (dvd_mul_left _ _)).trans ?_)
    exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  obtain ⟨z, hz⟩ := dy
  rw [mul_comm] at hz
  rw [hz] at hy' hu'
  have hdC : IsCoprime (u : ℤ) (d : ℤ) := hu.symm.isCoprime.of_isCoprime_of_dvd_right hd'
  obtain ⟨w, hw⟩ := hdC.dvd_of_dvd_mul_right hu'
  rw [mul_comm] at hw
  refine ⟨w, by rw [hz, hw, Nat.cast_mul, mul_assoc], ?_⟩
  rw [hw] at hy'
  have hmul := ((Int.natCast_modEq_iff.mpr he).mul_left q).symm.trans
    (Int.ModEq.mul_right_cancel' hd0 hy')
  apply Int.modEq_iff_dvd.mpr
  rw [Int.modEq_iff_dvd, ← sub_mul] at hmul
  exact (hu.pow_left t).isCoprime.dvd_of_dvd_mul_right hmul

/-- Data required of an integral replacement for a prime product. -/
structure LocalCore (ℓ t G : ℕ) where
  value : ℕ
  unit : ℕ
  positive : 0 < value
  unit_pos : 0 < unit
  bound : value ≤ ℓ^(t+1)
  unit_bound : unit ≤ ℓ^(t+1)
  coprime : ℓ.Coprime unit
  congr : (G : ℤ) ≡ (value : ℤ) [ZMOD (↑(ℓ^t) : ℤ)]
  division {q y : ℤ} : q * (G : ℤ) ≡ y [ZMOD (↑(ℓ^(t+1)) : ℤ)] →
    (unit : ℤ) ∣ y →
    ∃ w : ℤ, w * (value : ℤ) = y ∧ q ≡ w [ZMOD (↑(ℓ^t) : ℤ)]

theorem small_core {ℓ t : ℕ} (hℓ : ℓ.Prime) (ht : 0 < t)
    {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Nonempty (LocalCore ℓ t (∏ p ∈ s, p)) := by
  let g := ∏ p ∈ s.erase ℓ, p
  let d := if ℓ ∈ s then ℓ else 1
  have hd : d ∣ ℓ := by unfold d; split <;> simp
  have hd0 := Nat.pos_of_dvd_of_pos hd hℓ.pos
  have heq : (∏ p ∈ s, p) = g*d := by
    dsimp [g,d]
    split
    · exact (prod_erase_mul s (fun p => p) ‹ℓ ∈ s›).symm
    · rw [erase_eq_of_notMem ‹ℓ ∉ s›,mul_one]
  have hg : ¬ ℓ ∣ g := by
    intro h
    exact notMem_erase _ _ (prime_mem (fun p hp => hs p (mem_erase.mp hp).2) hℓ h)
  let u := g % ℓ^t
  have hu : ℓ.Coprime u := hℓ.coprime_iff_not_dvd.mpr fun h =>
    hg (((Nat.mod_modEq _ _).dvd_iff (dvd_pow_self _ ht.ne')).mp h)
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by
    intro h
    have hu' := hu
    rw [h, Nat.coprime_zero_right] at hu'
    exact hℓ.ne_one hu')
  have hul : u*d ≤ ℓ^(t+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.mod_lt _ (pow_pos hℓ.pos _)).le (Nat.le_of_dvd hℓ.pos hd)
  rw [heq]
  have hgu : g ≡ u [MOD ℓ^t] := (Nat.mod_modEq g _).symm
  refine ⟨⟨u*d,u,mul_pos hu0 hd0,hu0,hul,
    (Nat.le_mul_of_pos_right _ hd0).trans hul,hu,?_,?_⟩⟩
  · exact Int.natCast_modEq_iff.mpr (hgu.mul_right d)
  · exact fun h h' => replace_division hℓ hd hu hgu h h'

end Erdos451.Rates.Arithmetic
