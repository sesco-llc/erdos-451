module

public import Erdos451.Rates.Probe
public import OAI.NumberTheory.ABC.Residual.HassePower

/-!
# A common divisor in each probe block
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
open OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix

namespace Labels

variable {P : Params} {m r E U d : ℕ} {β : Type} [Fintype β] [DecidableEq β]
  {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
  (L : Labels P m r β a j F) (he : 0 < E)

def remaining (b : β) : ℕ :=
  (L.plan he).quota' P.T (order P) b (b,none) - order P

def divisor (b : β) : ℕ := L.G b ^ L.remaining he b

lemma divisor_pos (b : β) : 0 < L.divisor he b :=
  pow_pos (L.positive b) _

lemma divisor_coprime {b c : β} (h : b ≠ c) :
    (L.divisor he b).Coprime (L.divisor he c) :=
  ((L.coprime h).pow_left _).pow_right _

lemma probe_apply (t : P.Label) (b : β) (u : L.Row he) (c : Col P β r) :
    L.probe he t b u c =
    if u.1 = b then coeff c.val (translate (L.point t)
      ((L.plan he).h P.T (order P) b * monomial u.2.val 1)) else 0 := by
  rw [probe,WeightedPlan.S_apply,show Int.castRingHom ℤ = RingHom.id ℤ from Subsingleton.elim ..,
      MvPolynomial.map_id]

lemma divisor_dvd (b : β) (u : L.Row he) (c : Col P β r) :
    (L.divisor he b : ℤ) ∣ L.probe he none b u c := by
  rw [L.probe_apply]
  split
  case isFalse => exact dvd_zero _
  rw [divisor,Nat.cast_pow,← L.value_core, ← map_pow,coeff_translate]
  apply map_dvd
  unfold WeightedPlan.h
  refine dvd_trans ?_ (Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ c.le)
  exact Finset.dvd_prod_of_mem (fun e =>
    (L.plan he).g e ^ ((L.plan he).quota' P.T (order P) b e - order P))
    (Finset.mem_univ (b,none))

end Labels

end Erdos451.Rates
