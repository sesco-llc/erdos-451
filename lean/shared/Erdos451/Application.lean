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
# Subexponential upper bound in Erdős problem 451

The analytic step supplies a uniform hit for simultaneous intervals of positive
relative length. The reduction here uses binomial coefficients to bound the
products of primes, so no prime distribution theorem or lower bound on the
number of primes in the interval is needed.
-/

open Filter Real

namespace Erdos451

/-- The exact consequence of the simultaneous interval estimate used below. -/
def HitBound : Prop :=
  ∀ {δ η : ℝ}, 0 < δ → δ < 1 → 0 < η → η < 1 →
    ∃ K D : ℕ, ∀ (k N : ℕ) (s : Finset ℕ) (a : ℕ → ℕ),
      K ≤ k → D ≤ s.card →
      (∀ p ∈ s, Nat.Prime p ∧ k < p ∧ p < 2*k ∧ δ*p ≤ (p : ℝ) - k) →
      (∀ p ∈ s, ¬ p ∣ a p) →
      ((∏ p ∈ s, p : ℕ) : ℝ) ^ (2 * η) ≤ N →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧
        ∀ p ∈ s, k < a p * m % p ∨ a p * m % p = 0

private lemma binomial_bound {a : ℝ} (ha : 0 < a) {m k : ℕ}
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

private lemma prime_slice {a : ℝ} (ha : 0 < a) {s : Finset ℕ} {k : ℕ}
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

private lemma multiplier_unit {s : Finset ℕ} {k p : ℕ} (hk : 0 < k)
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

private lemma far_product {s : Finset ℕ} {k : ℕ} (hs : s ⊆ primeWindow k) :
    ((∏ p ∈ s, p : ℕ) : ℝ) ≤ exp (4 * k) := by
  rw [← mul_one (4 : ℝ)]
  refine prime_slice one_pos hs ?_
  intro p hp
  have ht : (p : ℝ) < 2 * k := by exact_mod_cast (mem_primeWindow.mp (hs hp)).2.1
  linarith

private lemma near_product {s : Finset ℕ} {k : ℕ} {a : ℝ} (ha : 0 < a)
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

private lemma choose_multiple (hh : HitBound) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ K D : ℕ, ∀ k : ℕ, K ≤ k → 3 ≤ k →
      (least k : ℝ) ≤ 2 * (2 * (k : ℝ)) ^ D * k ^ 2 * exp (12 * a * k) := by
  obtain ⟨K, D, hits⟩ := hh (δ := a ^ 2) (η := a) (by positivity)
    (by nlinarith) ha ha'
  refine ⟨K, D, ?_⟩
  intro k hk hk3
  have hkpos : 0 < k := by omega
  let s := (primeWindow k).filter fun p : ℕ => a ^ 2 * p ≤ (p : ℝ) - k
  let Q := ∏ p ∈ primeWindow k \ s, p
  let P := ∏ p ∈ s, p
  let A := k ^ 2 * Q
  have hs : s ⊆ primeWindow k := Finset.filter_subset _ _
  have hQ : (Q : ℝ) ≤ exp (4 * a * k) :=
    near_product ha (fun _ hw h => Finset.mem_filter.mpr ⟨hw, h⟩)
  have hA : 2 * k < A := by
    have hQpos : 0 < Q := Finset.prod_pos fun _ h =>
      (mem_primeWindow.mp (Finset.mem_sdiff.mp h).1).2.2.pos
    exact lt_of_lt_of_le (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hk3 hkpos)
      (Nat.le_mul_of_pos_right _ hQpos)
  have hsmall : ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ 2 * (2 * (k : ℝ)) ^ D * exp (8 * a * k) ∧
      ∀ p ∈ s, k < A * m % p ∨ A * m % p = 0 := by
    have hpow : 1 ≤ (2 * (k : ℝ)) ^ D :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2 * k by omega))
    have hexp : 1 ≤ exp (8 * a * k) := one_le_exp_iff.mpr (by positivity)
    by_cases hd : D ≤ s.card

    · let X : ℝ := (P : ℝ) ^ (2 * a)
      have hX : X ≤ exp (8 * a * k) := by
        calc
          _ ≤ exp (4 * k) ^ (2 * a) :=
            Real.rpow_le_rpow (by positivity) (far_product hs) (by positivity)
          _ = exp (8 * a * k) := by rw [← Real.exp_mul]; congr 1; ring
      have hwin : ∀ p ∈ s, p.Prime ∧ k < p ∧ p < 2*k ∧ a^2 * p ≤ (p : ℝ) - k := by
        intro p hp
        obtain ⟨hkp, h2, pp⟩ := mem_primeWindow.mp (hs hp)
        exact ⟨pp, hkp, h2, (Finset.mem_filter.mp hp).2⟩
      obtain ⟨m, hm, hm', hit⟩ := hits k ⌈X⌉₊ s (fun _ => A) hk hd hwin
        (fun _ hp => multiplier_unit hkpos hs hp) (Nat.le_ceil X)
      refine ⟨m, hm, ?_, hit⟩
      calc
        _ ≤ (⌈X⌉₊ : ℝ) := by exact_mod_cast hm'
        _ ≤ X + 1 := (Nat.ceil_lt_add_one (by unfold X; positivity)).le
        _ ≤ 2 * exp (8 * a * k) := by linarith
        _ ≤ _ := by gcongr; linarith
    · have hP : 0 < P := Finset.prod_pos fun _ hp => (mem_primeWindow.mp (hs hp)).2.2.pos
      refine ⟨P, hP, ?_, fun p hp => Or.inr (Nat.mod_eq_zero_of_dvd
        (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) A))⟩
      have hbound : P ≤ (2 * k) ^ D := by
        refine le_trans (Finset.prod_le_pow_card s id (2 * k) fun _ hp =>
          (mem_primeWindow.mp (hs hp)).2.1.le) ?_
        exact pow_le_pow_right₀ (by omega) (by omega)
      calc
        _ ≤ (2 * (k : ℝ)) ^ D := by exact_mod_cast hbound
        _ ≤ 2 * (2 * (k : ℝ)) ^ D := by linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hexp
  obtain ⟨m, hm, hm', hit⟩ := hsmall
  have hadm : Admissible k (A * m) := by
    refine (admissible_iff_residues _ _).mpr ⟨hA.trans_le (Nat.le_mul_of_pos_right _ hm), ?_⟩
    intro p hp
    by_cases h : p ∈ s
    · exact (hit p h).symm
    · have hq : p ∣ Q := Finset.dvd_prod_of_mem id (Finset.mem_sdiff.mpr ⟨hp, h⟩)
      exact Or.inl (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hq (k ^ 2)) m))
  calc
    _ ≤ ((A * m : ℕ) : ℝ) := by exact_mod_cast least_le hadm
    _ = (k : ℝ) ^ 2 * Q * m := by simp [A]
    _ ≤ (k : ℝ) ^ 2 * exp (4 * a * k) *
        (2 * (2 * (k : ℝ)) ^ D * exp (8 * a * k)) := by gcongr
    _ = _ := by
      rw [show 12 * a * k = 4 * a * k + 8 * a * k by ring, Real.exp_add]
      ring

private lemma polynomial_factor (D : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, 2 * (2 * (k : ℝ)) ^ D * k ^ 2 ≤ exp (a * k) := by
  have h := ((isLittleO_pow_exp_pos_mul_atTop (D + 2) ha).const_mul_left
    ((2 : ℝ) * 2 ^ D)).def (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), one_mul] at hk
  refine le_trans ?_ hk
  rw [mul_pow, pow_add, abs_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

/-- The subexponential upper bound follows from short simultaneous hits. -/
theorem upper_bound_of_hits (hh : HitBound) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (least k : ℝ) < Real.exp (ε * (k : ℝ)) := by
  intro ε hε
  let a := min (ε / 14) (1/2)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha' : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε' : 13 * a < ε := by linarith [show a ≤ ε / 14 from min_le_left _ _]
  obtain ⟨K, D, h⟩ := choose_multiple hh ha ha'
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 3,
    polynomial_factor D ha] with k hk hk3 hfactor
  calc
    _ ≤ _ := h k hk hk3
    _ ≤ exp (a * k) * exp (12 * a * k) :=
      mul_le_mul_of_nonneg_right hfactor (exp_pos _).le
    _ < _ := by
      rw [← exp_add, exp_lt_exp]
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      linarith [mul_lt_mul_of_pos_right hε' hkpos]

end Erdos451

