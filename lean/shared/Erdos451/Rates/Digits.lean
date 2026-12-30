module

public import Erdos451.Rates.Schedule
public import OAI.NumberTheory.ABC.Rational.ProbesDigits

/-!
# Coordinates for normal forms and their common factors
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates

open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective
open Filter MvPolynomial
open JetCount
open Fintype (card)
open Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open OAI.NumberTheory.ABC.Rational.Probes

abbrev Factor (β : Type) (r : ℕ) := β × Option (Fin r)
abbrev Axis (β : Type) (r k : ℕ) := Option (Factor β r × Fin k)

namespace Labels

variable {P : Params} {m r E U d : ℕ} {β : Type} [Fintype β]
  {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
  (L : Labels P m r β a j F)

def point (t : P.Label) : Axis β r P.k → ℤ
  | none => L.radix t
  | some (u,i) => L.digit t u i.val

lemma fits (u : Factor β r) : L.len u ≤ P.k := by
  rcases u with ⟨b,_|i⟩
  · exact L.core_len b
  exact (Nat.le_add_right ..).trans (L.len_bound b i)

def axis (u : Factor β r) (i : Fin (L.len u)) : Axis β r P.k :=
  some (u, Fin.castLE (L.fits u) i)

/-- A digit decoder over the integers. -/
def decoder (u : Factor β r) := Digits.poly none (L.axis u)

lemma decode (t : P.Label) (u : Factor β r) :
    eval (L.point t) (L.decoder u) = digitValue (L.len u) (L.radix t) (L.digit t u) := by
  simp [decoder,Digits.poly,axis,point,digitValue]
  rw [← Fin.sum_univ_eq_sum_range]

lemma decoder_degree (u : Factor β r) : (L.decoder u).totalDegree ≤ L.len u :=
  Digits.degree _ _

lemma decoder_norm (u : Factor β r) : ‖L.decoder u‖ ≤ exp (L.len u) :=
  (Digits.norm_le _ _).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

lemma value_core (b : β) : eval (L.point none) (L.decoder (b,none)) = L.G b := by
  rw [decode,L.recovers]

lemma at_target (x : Axis β r P.k) :
    |(L.point none x : ℝ)| ≤ exp (P.H / P.k + 1) := by
  rcases x with _ | ⟨u,i⟩
  · exact L.radix_height
  exact L.digit_height u i.val

lemma at_label (ℓ : P.primes) (x : Axis β r P.k) :
    |(L.point (some ℓ) x : ℝ)| ≤ exp (P.X^5) := by
  rcases x with _ | ⟨u,i⟩
  · exact L.radix_small ℓ
  exact L.digit_small ℓ u i.val

lemma congr (ℓ : P.primes) (x : Axis β r P.k) :
    (ℓ.val : ℤ)^P.s ∣ L.point none x - L.point (some ℓ) x := by
  rcases x with _ | ⟨u,i⟩
  · exact L.radix_congr ℓ
  exact L.digit_congr ℓ u i.val

end Labels

end Erdos451.Rates

