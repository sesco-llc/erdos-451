module

public import Sampling.Interface
public import OAI.NumberTheory.Vojta.Geometry.JetCounting.Deviation
import all OAI.NumberTheory.Vojta.Geometry.JetCounting.SimplexConcentration

/-!
# Concentration on one energy fiber

The center here is a real multiple of the odd harmonic sum. All tests share a
single fiber. The allowed deviation will vary with the test.
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Sampling

open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial Real

variable {α : Type} [Fintype α] {R m p : ℕ}

def center (m R : ℕ) : ℝ := oddH m * R

def regular (p R : ℕ) (T : ℝ) (e : Exps α m) : Prop :=
  dev p (center m R) e ≤ T * R


lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]

lemma bound_exp (I : Type) [Fintype I] (hn : 2 ≤ Fintype.card I) :
    bound I + 1 ≤ exp (8 * Fintype.card I) := by
  have ht : (2:ℝ) ≤ exp 1 := two_le_exp_one
  have hc : (2 * exp 5) ^ Fintype.card I ≤ exp ((Fintype.card I:ℝ) * 6) := by
    rw [Real.exp_nat_mul, show (6:ℝ) = 1+5 by norm_num, Real.exp_add]
    exact pow_le_pow_left₀ (by positivity) (by gcongr) _
  have hn' : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hx : (1:ℝ) ≤ exp ((Fintype.card I:ℝ)*6) := one_le_exp (by positivity)
  have hu : (3:ℝ) ≤ exp 2 := by linarith only [Real.add_one_le_exp 2]
  unfold bound
  calc
    _ ≤ exp ((Fintype.card I:ℝ)*6) * 3 := by linarith only [hc,hx]
    _ ≤ exp ((Fintype.card I:ℝ)*6) * exp 2 := by gcongr
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith

lemma moment (hp : 0 < p) (hR : 0 < R) (hsize : m ^ 2 * p ^ m ≤ R)
    (hn : 2 ≤ Fintype.card α) :
    ∃ cut : ℝ, ∃ g : Finset (Exps α m),
      (∀ e, e ∈ g ↔ shiftEn p e ≤ cut) ∧
      ∑ e ∈ g, exp (dev p (center m R) e / (2 * R)) <
        g.card * exp (8 * Fintype.card α) := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hs : (1/(R:ℝ)) * m^2 * (p:ℝ)^m ≤ 1 := by
    rw [mul_assoc, one_div, inv_mul_le_iff₀ hR', mul_one]
    exact_mod_cast hsize
  have hc : 1 / (R:ℝ) * center m R = oddH m := by unfold center; field_simp
  obtain ⟨cut, g, hg, ht⟩ := moment_grid α hp (by positivity) hs hc
  refine ⟨cut,g,hg,?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,sub_pos] at ht
  apply lt_of_le_of_lt _ (ht.trans_le <| mul_le_mul_of_nonneg_left (bound_exp _ hn) (by positivity))
  refine Finset.sum_le_sum fun e he => exp_le_exp.mpr ?_
  have h : shiftEn p e ≤ cut := (hg e).mp he
  rw [show (1 / (R:ℝ) / 2) = (2 * (R:ℝ))⁻¹ by field_simp,
    inv_mul_eq_div, err]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sub_nonneg.mpr h)) (by positivity)

lemma good_card {g : Finset (Exps α m)} (hn : 2 ≤ Fintype.card α) (hR : 0 < R)
    (ht : ∑ e ∈ g, exp (dev p (center m R) e / (2 * R)) <
      g.card * exp (8 * Fintype.card α)) :
    ∃ ok : Finset (Exps α m), ok ⊆ g ∧
      (∀ e ∈ ok, regular p R (32 * Fintype.card α) e) ∧
      (g.card:ℝ) / 2 < ok.card := by
  classical
  let ok := g.filter (regular p R (32 * Fintype.card α))
  have ho : ok ⊆ g := Finset.filter_subset _ _
  refine ⟨ok,ho,fun e he => (Finset.mem_filter.mp he).2,?_⟩
  have hn' : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast hn
  have hsmall : 2 * exp (8 * Fintype.card α) * ((g \ ok).card:ℝ) <
      g.card * exp (8 * Fintype.card α) := by
    apply lt_of_le_of_lt _ ht
    rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset : g \ ok ⊆ g) fun _ _ _ => (Real.exp_pos _).le)
    refine Finset.sum_le_sum fun e he => ?_
    obtain ⟨he, ho'⟩ := Finset.mem_sdiff.mp he
    have h : 32 * (Fintype.card α:ℝ) * R < dev p (center m R) e := by
      exact lt_of_not_ge (fun h => ho' (Finset.mem_filter.mpr ⟨he,h⟩))
    apply (mul_le_mul_of_nonneg_right two_le_exp_one (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp, le_div_iff₀ (by positivity)]
    nlinarith [show (0:ℝ) ≤ R by positivity]
  rw [mul_right_comm, mul_lt_mul_iff_left₀ (exp_pos _)] at hsmall
  have hcard : ((g \ ok).card:ℝ) + ok.card = g.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card ho
  linarith

end Erdos451.Rates.Sampling

