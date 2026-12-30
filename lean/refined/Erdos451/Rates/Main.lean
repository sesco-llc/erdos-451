module

public import Erdos451.Rates.LightSupply
public import Erdos451.Rates.Obstruction
public import Erdos451.Rates.Parameters
public import Sampling.Main

/-!
# Effective list size for simultaneous short residue conditions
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

/-- A directional cluster bound for any admissible slot count. -/
theorem direction_bound {width : ℕ → ℕ → ℕ} :
    Fits width → Sampling.WeightedSeed → DirectionBound width := by
  intro hw hseed m B hm hB s c S hp hx hz hl
  obtain ⟨P,hP,h⟩ := schedule_at hw hseed hm hB hl
  let r := 40000*m
  have hr : 2 ≤ r := h.rank
  have hc : card (Directions B r) = Price.frames m B := card_directions _ _
  have hc' : 2*B+1 ≤ card (Directions B r) := by
    rw [card_directions]
    exact Nat.le_self_pow (by omega) _
  have : Nontrivial (Directions B r) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [← hc] at h
  have hj := pivot_ne B r hB hr
  obtain ⟨F,hF,hD,ho⟩ := h.equation hj (direction_sum B r hB hr)
  have hm' : m ≤ P.s := by have := h.height_room; omega
  have hB' : B ≤ P.k := by have := h.directions; omega
  have hpx : (F.totalDegree : ℝ) ≤ P.X := (Nat.cast_le.mpr hD).trans h.degree_bound
  by_contra! hs
  apply ho
  refine Wide.light_supply (s:=s) (S:=S) (c:=c) hm hB hr hm' hB' h.rank_bound h.directions
    (profile_le B r hB hr) hj (profile_cover B r hB hr) hF hpx ?_ hp hz hx hP
  exact lt_of_le_of_lt (Nat.add_le_add_right hD _) hs

/-- Weighted directional bound with the independently verified concentration input. -/
theorem weighted_bound {width : ℕ → ℕ → ℕ} (h : Fits width) : DirectionBound width :=
  direction_bound h Sampling.weightedSeed

end Erdos451.Rates
