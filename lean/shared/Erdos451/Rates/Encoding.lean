module

public import Erdos451.Rates.Radix
public import Erdos451.Rates.Lengths

/-!
# Encoding congruent integers at all labels
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Arithmetic
open OAI.NumberTheory.ABC.Effective Real

variable {κ : Type} {P : Params}

structure Encoding (P : Params) (l : κ → ℕ) (v : P.Label → κ → ℤ) where
  radix : P.Label → ℤ
  digit : P.Label → κ → ℕ → ℤ
  radix_height : |(radix none : ℝ)| ≤ exp (P.H / P.k + 1)
  digit_height (u i) : |(digit none u i : ℝ)| ≤ exp (P.H / P.k + 1)
  radix_small (ℓ) : |(radix (some ℓ) : ℝ)| ≤ exp (P.X ^ 5)
  digit_small (ℓ u i) : |(digit (some ℓ) u i : ℝ)| ≤ exp (P.X ^ 5)
  radix_congr (ℓ : P.primes) : (ℓ.val : ℤ) ^ P.s ∣ radix none - radix (some ℓ)
  digit_congr (ℓ : P.primes) (u i) :
    (ℓ.val : ℤ) ^ P.s ∣ digit none u i - digit (some ℓ) u i
  value (t u) : digitValue (l u) (radix t) (digit t u) = v t u

private lemma cap_abs {ℓ : P.primes} {z : ℤ}
    (h : z.natAbs ≤ (cap P ℓ)^(P.k+7)) : |(z : ℝ)| ≤ exp (P.X ^ 5) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact le_trans (by exact_mod_cast h) (cap_height P ℓ)

private lemma cap_sub {ℓ : P.primes} {u v : ℤ}
    (he : u ≡ v [ZMOD (↑(ℓ.val^P.s) : ℤ)]) : (ℓ.val : ℤ) ^ P.s ∣ u - v := by
  rw [← Nat.cast_pow]
  exact Int.modEq_iff_dvd.mp he.symm

theorem encode {l : κ → ℕ} (hl : ∀ u, 0 < l u) (hk : ∀ u, l u ≤ P.k)
    {v : P.Label → κ → ℤ} (ht : ∀ u, (v none u).natAbs < base P ^ l u)
    (hc : ∀ (ℓ : P.primes) u, v none u ≡ v (some ℓ) u [ZMOD (↑(ℓ.val^P.s) : ℤ)])
    (hb : ∀ (ℓ : P.primes) u, (v (some ℓ) u).natAbs ≤ (cap P ℓ)^(P.k+5)) :
    Nonempty (Encoding P l v) := by
  choose a ha he using fun u => signed_digits (base_pos P) (ht u)
  have hh (ℓ : P.primes) : ℓ.val^P.s ≤ cap P ℓ :=
    Nat.pow_le_pow_right (P.prime ℓ).pos (Nat.le_succ _)
  have ht' (ℓ : P.primes) : 0 < ℓ.val^P.s := pow_pos (P.prime ℓ).pos _
  choose d hd hmod hsize using fun (ℓ : P.primes) u =>
    correct_digits (u := a u) (θ := (base P : ℤ)) (hl u) (hk u)
      (ht' ℓ) (hh ℓ) (cap_large P ℓ) (cap_two P ℓ)
      (by rw [he]; exact hc ℓ u) (hb ℓ u)
  refine ⟨⟨fun t => Option.elim t (base P : ℤ) (fun ℓ => trim (ℓ.val^P.s) (base P)),
    fun t => Option.elim t a d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using base_height P
  · intro u i
    change |(a u i : ℝ)| ≤ _
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact (Nat.cast_le.mpr (ha u i)).trans (base_height P)
  · intro ℓ
    refine cap_abs (ℓ := ℓ) ?_
    exact ((trim_bound (ht' ℓ) _).trans (hh ℓ)).trans (Nat.le_self_pow (by omega) _)
  · intro ℓ u i
    exact cap_abs (hsize ℓ u i)
  · intro ℓ
    exact cap_sub (ℓ := ℓ) (trim_mod _ _)
  · intro ℓ u i
    exact cap_sub (ℓ := ℓ) (hmod ℓ u i)
  · rintro (_|ℓ) u
    · exact he u
    · exact hd ℓ u

end Erdos451.Rates.Arithmetic
