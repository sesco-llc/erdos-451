/-
Adapted from openai/math d8a83e95f2784780115951f4e26343f0de305676.
Copyright OpenAI. Distributed under the Apache 2.0 license in verification/upstream/LICENSE-math.
Changes specialize the estimates to short integral direction profiles.
-/
module

public import Erdos451.Rates.Dimensions
public import Erdos451.Rates.Places
public import OAI.NumberTheory.ABC.Effective.Criterion

/-!
# Control of all the integral probe matrices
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

variable [Nontrivial β] [NeZero r]

/-- Probe matrices in the original price interface. -/
def probes (o : β) : LooseProbeData ℚ P.σ P.Label where
  Row := L.Row h.cap_pos
  Col := Col P β r
  Alt := β
  rowNe := ⟨⟨o,0⟩⟩
  first := o
  another := exists_ne _
  halt := by
    have hv : card β ≤ card (L.Row h.cap_pos) := by
      exact Fintype.card_le_of_injective (fun b => ⟨b,0⟩)
        (fun _ _ e => congrArg Sigma.fst e)
    change (card β : ℝ) ≤ (P.s:ℝ) * (card (L.Row h.cap_pos) : ℝ)
    exact_mod_cast hv.trans (Nat.le_mul_of_pos_left _ (NeZero.pos P.s))
  h := P.height
  h_pos := P.height_pos
  probe i b := (L.probe h.cap_pos i b).map Int.cast
  upper i b v u c := by
    simpa only [Matrix.map_apply, map_intCast] using
      place_upper (L.height_bound h.cap_pos i b u c) v
  disjoint i b hb u c hu c' := by
    have hh : L.probe h.cap_pos i o u c ≠ 0 := fun e =>
      hu (by rw [Matrix.map_apply,e,Int.cast_zero])
    rw [Matrix.map_apply,L.disjoint h.cap_pos i o b hb u c hh c',Int.cast_zero]
  aspect := h.aspect L


lemma controlled (hl : Light a L.G) (o : β) : Controlled P (h.probes L o) where
  height := rfl
  row := h.row_size L
  col := h.col_size
  saving := by
    obtain ⟨f,hf,hb⟩ := place_saving (s:=P.σ.zeta * P.height none)
      (L.probe h.cap_pos none) o (L.divisor h.cap_pos)
      (fun _ _ e => L.divisor_coprime h.cap_pos e)
      (L.divisor_dvd h.cap_pos)
      (fun u c => (L.target_bound h.cap_pos o u c).trans (exp_le_exp.mpr (h.saving L hl)))
    refine ⟨f,hf.light,?_,?_⟩
    · rw [hf.eq,neg_mul]
      exact le_rfl
    · intro v
      obtain ⟨b,hb⟩ := hb v
      refine ⟨b,fun u c => ?_⟩
      exact le_trans (le_of_eq (congrArg v.abv
        (map_intCast (algebraMap (𝓞 ℚ) ℚ) (L.probe h.cap_pos none b u c)))) (hb u c)
  congr ℓ b u c := by
    change (ℓ.val : 𝓞 ℚ) ∣
      (L.probe h.cap_pos none b u c : 𝓞 ℚ) - (L.probe h.cap_pos (some ℓ) b u c : 𝓞 ℚ)
    simpa using map_dvd (Int.castRingHom (𝓞 ℚ)) (L.probe_congr h.cap_pos ℓ b u c)

end Schedule

end Erdos451.Rates
