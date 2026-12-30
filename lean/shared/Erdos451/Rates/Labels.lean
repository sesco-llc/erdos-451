module

public import OAI.NumberTheory.ABC.Effective.Params
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Rat.Cast.Order

/-!
# Digit data for an integer tuple in prescribed directions
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates

open MvPolynomial Real
open OAI.NumberTheory.ABC.Effective

variable {β : Type} {r : ℕ}

/-- The common factor has index none. The r quotients have indices some i. -/
def digitValue (l : ℕ) (θ : ℤ) (d : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range l, d i * θ ^ i

/-- A tuple in each direction chart, with the normal forms split
into the factor belonging to that direction and an integer quotient.
Only the target factors enter the arithmetic saving. -/
structure Labels (P : Params) (m r : ℕ) (β : Type) [Fintype β]
    (a : β → Fin r → ℤ) (j : β → Fin r)
    (F : MvPolynomial (Fin r) ℚ) where
  nonzero (b : β) : a b (j b) ≠ 0
  y : P.Label → Fin r → ℤ
  avoids (t : P.Label) : eval (fun i => (y t i : ℚ)) F ≠ 0
  len : β × Option (Fin r) → ℕ
  len_pos (u) : 0 < len u
  len_bound (b i) : len (b, some i) + (if i = j b then 0 else len (b, none)) ≤ P.k
  core_len (b) : len (b, none) ≤ P.k
  radix : P.Label → ℤ
  digit : P.Label → β × Option (Fin r) → ℕ → ℤ
  radix_height : |(radix none : ℝ)| ≤ exp (P.H / P.k + 1)
  digit_height (u i) : |(digit none u i : ℝ)| ≤ exp (P.H / P.k + 1)
  radix_small (ℓ) : |(radix (some ℓ) : ℝ)| ≤ exp (P.X ^ 5)
  digit_small (ℓ u i) : |(digit (some ℓ) u i : ℝ)| ≤ exp (P.X ^ 5)
  radix_congr (ℓ : P.primes) : (ℓ.val : ℤ) ^ P.s ∣ radix none - radix (some ℓ)
  digit_congr (ℓ : P.primes) (u i) :
    (ℓ.val : ℤ) ^ P.s ∣ digit none u i - digit (some ℓ) u i
  G : β → ℕ
  positive (b) : 0 < G b
  coprime {b c} : b ≠ c → (G b).Coprime (G c)
  saving : (1 + 1 / (3 * (m : ℝ))) * P.H ≤ ∑ b, log (G b)
  recovers (b) : digitValue (len (b, none)) (radix none) (digit none (b, none)) = G b
  relation (t b i) :
    let val := fun u => digitValue (len u) (radix t) (digit t u)
    val (b, some i) * (if i = j b then 1 else val (b, none)) =
      if i = j b then y t i else a b (j b) * y t i - a b i * y t (j b)

end Erdos451.Rates

