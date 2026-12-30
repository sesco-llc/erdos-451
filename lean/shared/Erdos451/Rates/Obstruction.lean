/-
Adapted from openai/math d8a83e95f2784780115951f4e26343f0de305676.
Copyright OpenAI. Distributed under the Apache 2.0 license in verification/upstream/LICENSE-math.
Changes specialize the estimates to short integral direction profiles.
-/
module

public import Erdos451.Rates.Control
public import OAI.NumberTheory.ABC.Effective.OneTarget
import Mathlib.Tactic.Linarith

/-!
# A single label tuple cannot realize the directional products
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
open NumberField OAI.NumberTheory.Transcendence.Arith

namespace Schedule

variable {P : Params} {m r E U d : ℕ} {β : Type} [Fintype β] [DecidableEq β]
  {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
  (h : Schedule P m r (card β) E U d) (L : Labels P m r β a j F)

include h L in
theorem impossible [Nontrivial β] (hl : Light a L.G)
    (w : Descent.Works (good P E U a j) P.s F) : False := by
  have hr := h.rank
  let hr' : NeZero r := ⟨by omega⟩
  let o : β := Classical.ofNonempty
  apply one_target P ℚ
  refine {
    toLooseProbeData := h.probes L o
    controlled := h.controlled L hl o
    Axis := Axis β r P.k
    axis_bound := h.axes
    z := L.point
    z_none := ?_
    z_some := L.at_label
    z_congr := L.congr
    cert := ?_
  }
  · intro x
    refine (L.at_target x).trans (exp_le_exp.mpr ?_)
    rw [mul_div_assoc]
    linarith only [Limits.one_digit P]
  · refine (h.certificates L w (h.axes.trans (Limits.inputs P)) o).mono ?_
    rintro p ⟨hp,hc⟩
    let red : 𝓞 ℚ →+* ZMod p :=
      (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
    refine ⟨hp,red,fun t => ?_⟩
    have he : (fun i b => ((h.probes L o).probe i b).map red) =
        (fun i b => (L.probe h.cap_pos i b).map (Int.castRingHom (ZMod p))) := by
      funext i b u c
      exact map_intCast red _
    rw [he]
    exact hc t

/-- For each finite family of integral directions of the prescribed size,
one rational equation captures every possible source of the savings. -/
theorem equation [Nontrivial β] (h : Schedule P m r (card β) E U d)
    (hj : ∀ b, a b (j b) ≠ 0)
    (ha : ∑ b, exp (-2*expense (a b)) ≤ (4:ℝ)^r) :
    ∃ F : MvPolynomial (Fin r) ℚ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ¬ ∃ L : Labels P m r β a j F, Light a L.G := by
  obtain ⟨F,hF,hD,w⟩ := h.exceptional hj ha
  exact ⟨F,hF,hD,fun ⟨L,hl⟩ => h.impossible L hl w⟩

end Schedule

end Erdos451.Rates
