module

public import Erdos451.Rates.Labels
public import Erdos451.Rates.Costs
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Degree
public import OAI.NumberTheory.ABC.Effective.Bounds

/-!
# The numerical hypotheses for simultaneous direction tests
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

/-- The conditions needed from a function choosing the Witt length. -/
def Fits (width : ℕ → ℕ → ℕ) : Prop :=
  ∀ m B, 2 ≤ m → 1 ≤ B →
    let r := 40000*m
    let s := width m B
    10^10 ≤ s ∧ 100*r^2 ≤ s ∧ Price.frames m B ≤ Price.digits s ∧
    r ≤ Sampling.ceilOdd (s-1)

/-- Parameters of a single application. The count b is the number of
directions. E is the exponent cap. U is the unit of the probe degree.
The integer d bounds the exceptional equation. -/
structure Schedule (P : Params) (m r b E U d : ℕ) : Prop where
  complexity : 2 ≤ m
  dimension : r = 40000*m
  cap : E = r^2
  length : Sampling.WeightedSeed
  harmonic : r ≤ Sampling.ceilOdd (P.s-1)
  unit : U = Price.scale r (P.s-1)
  degree : d = (Zero.rise r)^[P.s - 1] U
  room : 100*E ≤ P.s
  directions : b ≤ P.k
  divides : U ∣ P.T
  degree_bound : (d : ℝ) ≤ P.X

namespace Schedule

variable {P : Params} {m r b E U d : ℕ} (h : Schedule P m r b E U d)

include h

lemma rank : 2 ≤ r := by rw [h.dimension]; have := h.complexity; omega
lemma cap_pos : 0 < E := by have := h.rank; rw [h.cap]; positivity
lemma rank_bound : r ≤ P.s := by
  have h1 := h.room
  rw [h.cap] at h1
  exact (Nat.le_self_pow (by decide) r (n:=2)).trans (by omega)

lemma height_room : 10000*m ≤ P.s := by
  have := h.rank_bound
  have hr := h.room
  rw [h.cap] at hr
  have hsq : r ≤ r^2 := Nat.le_self_pow (by decide) _
  rw [h.dimension] at hsq hr
  omega

lemma margin : 2*(E+P.s)*(r*(10*E+2)) ≤ P.s^3 := by
  have hr := h.rank_bound
  have he := h.room
  have hp := h.cap_pos
  calc
    _ ≤ 2*(P.s+P.s)*(P.s*(10*E+2)) := by gcongr; omega
    _ = P.s*P.s*(4*(10*E+2)) := by ring
    _ ≤ P.s*P.s*P.s := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma cube : P.s^3 ≤ U := by
  have hs : 1 < P.s := by have := h.height_room; have := h.complexity; omega
  have hr := h.rank
  rw [h.unit, Price.scale, Nat.sub_add_cancel (by omega : 1 ≤ P.s)]
  exact Nat.le_mul_of_pos_left _ (by positivity)

end Schedule

end Erdos451.Rates
