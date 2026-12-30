module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Degree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Sampling.Interface

/-!
# An explicit height threshold and cardinality bound for clusters
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates

open OAI.NumberTheory.ABC OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Real

namespace Price

def frames (m B : ℕ) := (2*B+1)^(40000*m)

def scale (r u : ℕ) :=
  r * (Sampling.ceilOdd u + 33) * (u+1)^3

def unit (m s : ℕ) := scale (40000*m) (s-1)

def degree (m s : ℕ) :=
  (Zero.rise (40000*m))^[s - 1] (unit m s)

def digits (s : ℕ) := 2^(2*s^300)

/-- Lower bound for the logarithm of the product of the primes. -/
def threshold (m s : ℕ) :=
  2 * (2^(4000*(digits s)^10000) + (degree m s)^1000 + 2*(s)^3*unit m s)

/-- Upper bound for the size of one cluster. -/
def listSize (m B s : ℕ) := degree m s + (40000*m)^2*(2*B+1)^2

end Price

def DirectionBound (width : ℕ → ℕ → ℕ) : Prop :=
  ∀ (m B : ℕ), 2 ≤ m → 1 ≤ B →
    ∀ (s : Finset ℕ) (c : ℕ → ℕ) (S : Finset ℤ),
      (∀ p ∈ s, Nat.Prime p) →
      (∀ z ∈ S, |(z : ℝ)| ≤ ((∏ p ∈ s, p : ℕ) : ℝ) ^ (1 - 1 / (m : ℝ))) →
      (∀ z ∈ S, ∃ h : ℕ → ℤ,
        (∀ p ∈ s, (h p).natAbs ≤ B ∧ z ≡ (c p : ℤ) * h p [ZMOD (p : ℤ)]) ∧
        ∑ p ∈ s, log (1 + ((h p).natAbs : ℝ)) * log (p : ℝ) ≤
          360 * log ((∏ p ∈ s, p : ℕ) : ℝ)) →
      (Price.threshold m (width m B) : ℝ) ≤ Real.log ((∏ p ∈ s, p : ℕ) : ℝ) →
      S.card ≤ Price.listSize m B (width m B)

end Erdos451.Rates
