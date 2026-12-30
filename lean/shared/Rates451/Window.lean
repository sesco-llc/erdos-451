module

public import Erdos451.Interface
public import Erdos451.Problem
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Explicit bounds on the two portions of the prime interval

These elementary lemmas are reproduced from Erdos451.Application,
with local names for use in the finite estimate. The original
subexponential theorem and its proof are unchanged.
-/

open Filter Real

namespace Erdos451.Rates

lemma binomial_bound {a : ℝ} (ha : 0 < a) {m k : ℕ}
    (hm : m ≤ k) (hm' : (m : ℝ) ≤ 2 * a ^ 2 * k) :
    (((m + k).choose m : ℕ) : ℝ) ≤ exp (4 * a * k) := by
  have h₁ : (((m + k).choose m : ℕ) : ℝ) * a ^ m ≤ exp ((↑(m + k) : ℝ) * a) := by
    calc
      _ ≤ (((↑(m + k) : ℝ) ^ m / m.factorial) * a ^ m) :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div m (m + k)) (by positivity)
      _ = ((↑(m + k) : ℝ) * a) ^ m / m.factorial := by rw [mul_pow, div_mul_eq_mul_div]
      _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) _
  have h₂ : (a⁻¹) ^ m ≤ exp (m * a⁻¹) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp a⁻¹]) _
  have h₃ : (m : ℝ) * a⁻¹ ≤ 2 * a * k := by
    rw [← div_eq_mul_inv, div_le_iff₀ ha]
    linarith
  calc
    _ = ((((m + k).choose m : ℕ) : ℝ) * a ^ m) * (a⁻¹) ^ m := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, mul_one]
    _ ≤ exp ((↑(m + k) : ℝ) * a) * exp (m * a⁻¹) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_add, Real.exp_le_exp, Nat.cast_add]
      have hmk : (m : ℝ) ≤ k := by exact_mod_cast hm
      linarith [mul_le_mul_of_nonneg_right hmk ha.le]

lemma prime_slice {a : ℝ} (ha : 0 < a) {s : Finset ℕ} {k : ℕ}
    (hs : s ⊆ primeWindow k)
    (hw : ∀ p ∈ s, (p : ℝ) - k ≤ 2 * a ^ 2 * k) :
    ((∏ p ∈ s, p : ℕ) : ℝ) ≤ exp (4 * a * k) := by
  let m := min k ⌊2 * a ^ 2 * k⌋₊
  have hm : m ≤ k := min_le_left _ _
  have hm' : (m : ℝ) ≤ 2 * a ^ 2 * k := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast (show m ≤ ⌊2 * a ^ 2 * k⌋₊ from min_le_right _ _)
  have hpos : 0 < (m + k).choose m := Nat.choose_pos (by omega)
  have sub : s ⊆ ((m + k).choose m).primeFactors := by
    intro p hp
    obtain ⟨hk, h2, prime⟩ := mem_primeWindow.mp (hs hp)
    have hdist : p - k ≤ m := by
      refine le_min (by omega) (Nat.le_floor ?_)
      rw [Nat.cast_sub hk.le]
      exact hw p hp
    exact Nat.mem_primeFactors.mpr
      ⟨prime, prime.dvd_choose_add (by omega) hk (by omega), hpos.ne'⟩
  have hd : (∏ p ∈ s, p) ∣ (m + k).choose m :=
    (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
  exact le_trans (by exact_mod_cast Nat.le_of_dvd hpos hd) (binomial_bound ha hm hm')

lemma multiplier_unit {s : Finset ℕ} {k p : ℕ} (hk : 0 < k)
    (hs : s ⊆ primeWindow k) (hp : p ∈ s) :
    ¬ p ∣ k ^ 2 * ∏ q ∈ primeWindow k \ s, q := by
  obtain ⟨hkp, _, pp⟩ := mem_primeWindow.mp (hs hp)
  intro hd
  rcases pp.dvd_mul.mp hd with h | h
  · exact hkp.not_ge (Nat.le_of_dvd hk (pp.dvd_of_dvd_pow h))
  · obtain ⟨q, hq, hpq⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff id).mp h
    obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp hq
    have heq := (Nat.prime_dvd_prime_iff_eq pp (mem_primeWindow.mp hw).2.2).mp hpq
    exact hn (heq ▸ hp)

lemma far_product {s : Finset ℕ} {k : ℕ} (hs : s ⊆ primeWindow k) :
    ((∏ p ∈ s, p : ℕ) : ℝ) ≤ exp (4 * k) := by
  rw [← mul_one (4 : ℝ)]
  refine prime_slice one_pos hs ?_
  intro p hp
  have ht : (p : ℝ) < 2 * k := by exact_mod_cast (mem_primeWindow.mp (hs hp)).2.1
  linarith

lemma near_product {s : Finset ℕ} {k : ℕ} {a : ℝ} (ha : 0 < a)
    (hs : ∀ p ∈ primeWindow k, a ^ 2 * p ≤ (p : ℝ) - k → p ∈ s) :
    ((∏ p ∈ primeWindow k \ s, p : ℕ) : ℝ) ≤ exp (4 * a * k) := by
  refine prime_slice ha Finset.sdiff_subset ?_
  intro p hp
  obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp hp
  have ht : (p : ℝ) < 2 * k := by exact_mod_cast (mem_primeWindow.mp hw).2.1
  calc
    _ ≤ a ^ 2 * p := (lt_of_not_ge (fun hb => hn (hs p hw hb))).le
    _ ≤ a ^ 2 * (2 * k) := by gcongr
    _ = _ := by ring

end Erdos451.Rates
