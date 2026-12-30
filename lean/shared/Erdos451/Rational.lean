module

public import Erdos451.Interface
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

/-!
# Rational specialization of the joint radical estimate

The normalization of height over ℚ is the logarithmic height of the reduced
fraction. Each contributing finite place injects into the set of primes in
the numerators, differences and denominators of the entire tuple.
-/

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open NumberField
open scoped BigOperators

namespace Erdos451

private lemma height_Q (q : ℚ) : height q = qHeight q := by
  simp [height_eq, Rat.logHeight₁_eq_log_max, qHeight]

private lemma integral_unit (v : FinPlace ℚ) (m : ℤ)
    (hm : m ≠ 0) (h : v.resPrime.val ∉ m.natAbs.primeFactors) :
    v.abv (m : ℚ) = 1 := by
  have hn : (m : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [v.intCast_mem, Int.natCast_dvd]
    exact fun hd => h (Nat.mem_primeFactors.mpr
      ⟨v.resPrime.property, hd, Int.natAbs_ne_zero.mpr hm⟩)
  simpa using (v.abv_eq_one_iff _).mpr hn

private lemma rational_units (v : FinPlace ℚ) (q : ℚ) (hq : q ≠ 0) (hq' : q ≠ 1)
    (hd : v.resPrime.val ∉ q.den.primeFactors)
    (hn : v.resPrime.val ∉ markFactors 0 q) (ht : v.resPrime.val ∉ markFactors 1 q) :
    (Place.fin v).abv q = 1 ∧ (Place.fin v).abv (1 - q) = 1 := by
  have hnum : v.abv (q.num : ℚ) = 1 :=
    integral_unit v _ (mt Rat.num_eq_zero.mp hq) (by simpa [markFactors] using hn)
  have hden : v.abv (q.den : ℚ) = 1 := by
    simpa using integral_unit v (q.den : ℤ) (by exact_mod_cast q.den_ne_zero)
      (by simpa using hd)
  have hz : q.num - (q.den : ℤ) ≠ 0 := by
    intro h
    apply hq'
    have hd' : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    exact (Rat.num_div_den q).symm.trans (by rw [sub_eq_zero.mp h]; simp [hd'])
  have hdiff := integral_unit v _ hz (by simpa [markFactors] using ht)
  have he : 1 - q = -(((q.num - (q.den : ℤ) : ℤ) : ℚ) / q.den) := by
    have hd' : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [Int.cast_sub, Int.cast_natCast, sub_div, Rat.num_div_den, div_self hd', neg_sub]
  rw [Place.abv_fin, he]
  constructor
  · exact (congrArg v.abv (Rat.num_div_den q)).symm.trans
      (by rw [map_div₀, hnum, hden, div_one])
  · rw [AbsoluteValue.map_neg, map_div₀, hdiff, hden, div_one]

variable {ι : Type} [Fintype ι] {z : ι → ℚ}

private lemma radical_prime (h₀ : ∀ i, z i ≠ 0) (h₁ : ∀ i, z i ≠ 1)
    (v : FinPlace ℚ) (hv : jointRad z (.fin v) ≠ 0) :
    v.resPrime.val ∈ markedPrimes {0, 1} z := by
  by_contra hn
  apply hv
  unfold jointRad
  apply ite_eq_left
  intro i
  have hi : v.resPrime.val ∉ (z i).den.primeFactors ∪
      ({0, 1} : Finset ℚ).biUnion (fun a => markFactors a (z i)) := fun hm =>
    hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)
  simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hi
  exact rational_units v _ (h₀ i) (h₁ i) hi.1 (hi.2 0 (by simp)) (hi.2 1 (by simp))

private lemma fin_step (v : FinPlace ℚ) (hv : jointRad z (.fin v) ≠ 0) :
    jointRad z (.fin v) = Real.log (v.resPrime.val : ℝ) := by
  have he : v.e = 1 := Nat.eq_one_of_mul_eq_one_right
    (show v.e * v.f = 1 from (Place.fin v).rat_deg)
  unfold jointRad at hv ⊢
  split_ifs with h
  · exact (hv (ite_eq_left h)).elim
  · simp [step, he]

private lemma rational_radical (h₀ : ∀ i, z i ≠ 0) (h₁ : ∀ i, z i ≠ 1) :
    Gauge.mean (jointRad z) ≤ logMass (markedPrimes {0, 1} z) := by
  classical
  have hf := (Gauge.light_place _).mp (light_jointRad h₀ h₁)
  have hff : Function.HasFiniteSupport (fun v : FinPlace ℚ => jointRad z (.fin v)) :=
    hf.comp_of_injective Place.fin_injective
  let s := hff.toFinset
  let p := fun v : FinPlace ℚ => v.resPrime.val
  have hi : Function.Injective p := fun _ _ e => FinPlace.rat_resPrime_injective
    (Subtype.ext e)
  have hm (v : FinPlace ℚ) : v ∈ s ↔ jointRad z (.fin v) ≠ 0 :=
    Set.Finite.mem_toFinset _
  have hsub : s.image p ⊆ markedPrimes {0, 1} z := by
    intro q hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact radical_prime h₀ h₁ _ ((hm v).mp hv)
  have hinf (w : InfinitePlace ℚ) : jointRad z (.inf w) = 0 := by
    unfold jointRad
    split <;> rfl
  rw [Gauge.mean_place]
  simp only [Place.rat_weight, one_mul, Place.finsum_split hf, hinf, Finset.sum_const_zero,
    zero_add]
  rw [finsum_eq_sum_of_support_subset _ (s := s) (fun v => (hm v).mpr)]
  calc
    _ = logMass (s.image p) := by
      rw [logMass, Finset.sum_image hi.injOn]
      exact Finset.sum_congr rfl (fun v hv => fin_step v ((hm v).mp hv))
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro q _ _
      by_cases hq : q = 0
      · simp [hq]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq)

/-- Specialize the field to ℚ, reserving the field cost in the additive constant. -/
theorem joint_of_oai (h : JointRadicalBound) : JointBound := by
  intro ι _ δ hδ
  obtain ⟨P, hP, hp⟩ := h ι δ hδ
  obtain ⟨C, hc⟩ := hp 1 one_pos
  refine ⟨P, C * cost 1 ℚ, hP, ?_⟩
  intro z hz hz'
  have h₀ (i : ι) : z i ≠ 0 := fun he => hz' i (by simp [he])
  have h₁ (i : ι) : z i ≠ 1 := fun he => hz' i (by simp [he])
  have hq := hc ℚ z (by rw [MvPolynomial.aeval_eq_eval]; exact hz) h₀ h₁
  simp only [height_Q] at hq
  exact hq.trans (add_le_add_left (rational_radical h₀ h₁) _)

end Erdos451

