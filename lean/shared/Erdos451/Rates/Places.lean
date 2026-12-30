/-
Adapted from openai/math d8a83e95f2784780115951f4e26343f0de305676.
Copyright OpenAI. Distributed under the Apache 2.0 license in verification/upstream/LICENSE-math.
Changes specialize the estimates to short integral direction profiles.
-/
module

public import Erdos451.Rates.Saving
public import OAI.NumberTheory.ABC.Effective.Controlled
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Basic
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Passing the integral saving to a family of places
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
open OAI.NumberTheory.Transcendence.Arith.Gauge

private lemma inf_abv_int (v : InfinitePlace ℚ) (n : ℤ) :
    (Place.inf v).abv n = |(n : ℝ)| :=
  (v.map_intCast n).trans (Int.norm_eq_abs n)

private lemma fin_abv_le_one (v : FinPlace ℚ) (n : ℤ) : v.abv n ≤ 1 := by
  simpa only [map_intCast] using v.abv_le_one (n : 𝓞 ℚ)

lemma place_upper {b : ℝ} {n : ℤ} (h : |(n : ℝ)| ≤ exp b) (v : Place ℚ) :
    v.abv n ≤ exp (arch v b) := by
  cases v with
  | inf w =>
    rw [inf_abv_int, arch_eq (v := Place.inf w) rfl]
    exact h
  | fin w =>
    rw [arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w), exp_zero]
    exact fin_abv_le_one w _

variable {β : Type} [Fintype β] [Nonempty β]

/-- At most one of the coprime divisors is a nonunit at a given place. -/
private lemma single_divisor {d : β → ℕ}
    (hc : Pairwise fun i j => (d i).Coprime (d j)) (v : FinPlace ℚ) :
    ∃ i, ∀ j ≠ i, v.abv (d j) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ j ≠ i, ¬ v.resPrime.val ∣ d j := by
    by_cases h : ∃ i, v.resPrime.val ∣ d i
    · obtain ⟨i, hi⟩ := h
      refine ⟨i, fun j hji hj => ?_⟩
      exact Nat.not_coprime_of_dvd_of_dvd v.resPrime.property.one_lt hj hi (hc hji)
    · exact ⟨Classical.ofNonempty, fun j _ hj => h ⟨j, hj⟩⟩
  refine ⟨i, fun j hji => ?_⟩
  have hn : (d j : 𝓞 ℚ) ∉ v.asIdeal := mt (v.natCast_mem _).mp (hi j hji)
  simpa only [map_natCast] using (v.abv_eq_one_iff _).mpr hn

/-- Integer cost transfer for an arbitrary nonempty family of alternatives.
The proof generalizes the three alternatives in OpenAI's Rational.Transfer. -/
lemma place_saving {R C : Type} {s : ℝ} (M : β → Matrix R C ℤ) (o : β)
    (d : β → ℕ) (hc : Pairwise fun i j => (d i).Coprime (d j))
    (hdiv : ∀ i r c, (d i : ℤ) ∣ M i r c)
    (hbound : ∀ r c, |(M o r c : ℝ)| ≤ exp ((∑ i, log (d i)) - s)) :
    ∃ f : Place ℚ → ℝ, HasMean f (-s) ∧
      ∀ v, ∃ i, ∀ r c, v.abv (M i r c) ≤ exp (f v) := by
  have hm : HasMean (fun v : Place ℚ => ∑ i, log (v.abv (d i))) 0 := by
    simpa only [Finset.sum_const_zero] using
      hasMean_sum (s := Finset.univ)
        (f := fun i (v : Place ℚ) => log (v.abv (d i)))
        (m := fun _ => 0) (fun i _ => hasMean_log _)
  refine ⟨fun v => (∑ i, log (v.abv (d i))) - arch v s, ?_, ?_⟩
  · simpa only [zero_sub] using hm.sub (hasMean_arch s)
  intro v
  cases v with
  | inf w =>
    refine ⟨o, fun r c => ?_⟩
    have he (i) : (Place.inf w).abv (d i) = d i := w.map_natCast _
    simpa only [he, arch_eq (v := Place.inf w) rfl, inf_abv_int] using hbound r c
  | fin w =>
    obtain ⟨i, hi⟩ := single_divisor hc w
    refine ⟨i, fun r c => ?_⟩
    dsimp only
    rw [Place.abv_fin, arch_eq_zero (v := Place.fin w) (Place.not_isInf_fin w), sub_zero,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · obtain ⟨k, hk⟩ := hdiv i r c
      refine le_trans ?_ (le_exp_log _)
      rw [hk, Int.cast_mul, Int.cast_natCast, map_mul]
      exact mul_le_of_le_one_right (w.abv.nonneg _) (fin_abv_le_one w k)
    · intro j _ hji
      rw [hi j hji, log_one]

end Erdos451.Rates

