module

public import Erdos451.Rates.Labels
public import Mathlib.Data.Int.ModEq
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Signed radix expansions and congruent corrections

The constant digit of a replacement absorbs the difference between the
prescribed value and the polynomial in the reduced digits.
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Arithmetic
open Finset

private def first (a : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => u i

private theorem natural_digits {a t l : ℕ} (ht : 0 < t) (ha : a < t^l) :
    ∃ u : ℕ → ℕ, (∀ i, u i < t) ∧ ∑ i ∈ range l, u i * t^i = a := by
  induction l generalizing a with
  | zero =>
    rw [pow_zero] at ha
    exact ⟨fun _ => 0, fun _ => ht, by simp [show a = 0 by omega]⟩
  | succ l ih =>
    rw [pow_succ] at ha
    obtain ⟨u, hu, he⟩ := ih ((Nat.div_lt_iff_lt_mul ht).mpr ha)
    refine ⟨first (a%t) u, ?_, ?_⟩
    · rintro (_|i)
      · exact Nat.mod_lt a ht
      · exact hu i
    · rw [sum_range_succ']
      simp only [first, pow_zero, mul_one, pow_succ, ← mul_assoc, ← sum_mul, he,
        mul_comm (a/t), add_comm _ (a%t), Nat.mod_add_div]

theorem signed_digits {t l : ℕ} {a : ℤ} (ht : 0 < t) (ha : a.natAbs < t^l) :
    ∃ u : ℕ → ℤ, (∀ i, (u i).natAbs ≤ t) ∧ digitValue l t u = a := by
  obtain ⟨u, hu, he⟩ := natural_digits ht ha
  have he' : ∑ i ∈ range l, (u i : ℤ) * (t : ℤ)^i = (a.natAbs : ℤ) := by
    exact_mod_cast he
  rcases le_total 0 a with h|h
  · exact ⟨fun i => u i, fun i => (Int.natAbs_natCast _).trans_le (hu i).le,
      by rw [digitValue, he', Int.natCast_natAbs, abs_of_nonneg h]⟩
  · refine ⟨fun i => -(u i : ℤ), fun i => by simpa using (hu i).le, ?_⟩
    simp only [digitValue, neg_mul, sum_neg_distrib, he', Int.natCast_natAbs,
      abs_of_nonpos h, neg_neg]

def trim (t : ℕ) (a : ℤ) : ℤ := a % (t : ℤ)

theorem trim_mod (t : ℕ) (a : ℤ) : a ≡ trim t a [ZMOD (t : ℤ)] := by
  simp [trim, Int.ModEq]

theorem trim_bound {t : ℕ} (ht : 0 < t) (a : ℤ) : (trim t a).natAbs ≤ t := by
  have ht' : 0 < (t : ℤ) := by exact_mod_cast ht
  have hh := Int.emod_nonneg a ht'.ne'
  have hu := Int.emod_lt_of_pos a ht'
  unfold trim
  omega

private theorem trim_value (l t : ℕ) (u : ℕ → ℤ) (θ : ℤ) :
    digitValue l θ u ≡ digitValue l (trim t θ) (fun i => trim t (u i)) [ZMOD (t : ℤ)] := by
  rw [Int.modEq_iff_dvd, digitValue, digitValue, ← sum_sub_distrib]
  exact Finset.dvd_sum fun i _ =>
    Int.modEq_iff_dvd.mp ((trim_mod t (u i)).mul ((trim_mod t θ).pow i))

private theorem trim_size {l t k R : ℕ} (ht : 0 < t) (ht' : t ≤ R)
    (hl : l ≤ k) (hk : k ≤ R) (u : ℕ → ℤ) (θ : ℤ) :
    (digitValue l (trim t θ) (fun i => trim t (u i))).natAbs ≤ R^(k+1) := by
  have hR := ht.trans_le ht'
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range l, R^k := by
      refine sum_le_sum ?_
      intro i hi
      rw [Int.natAbs_mul, Int.natAbs_pow]
      calc
        _ ≤ R * R^i := Nat.mul_le_mul ((trim_bound ht _).trans ht')
          (Nat.pow_le_pow_left ((trim_bound ht _).trans ht') _)
        _ = R^(i+1) := by rw [pow_succ, mul_comm]
        _ ≤ R^k := Nat.pow_le_pow_right hR ((mem_range.mp hi).trans_le hl)
    _ = l * R^k := by simp
    _ ≤ R^(k+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (hl.trans hk)

/-- The replacement value is an arbitrary signed integer of controlled size
in the correct congruence class. -/
theorem correct_digits {l t k R : ℕ} (hl0 : 0 < l) (hl : l ≤ k)
    (ht : 0 < t) (ht' : t ≤ R) (hk : k ≤ R) (hR : 2 ≤ R)
    {u : ℕ → ℤ} {θ y : ℤ} (he : digitValue l θ u ≡ y [ZMOD (t : ℤ)])
    (hy : y.natAbs ≤ R^(k+5)) :
    ∃ v : ℕ → ℤ, digitValue l (trim t θ) v = y ∧
      (∀ i, u i ≡ v i [ZMOD (t : ℤ)]) ∧ ∀ i, (v i).natAbs ≤ R^(k+7) := by
  let w := fun i => trim t (u i)
  let z := digitValue l (trim t θ) w
  let v := fun i => w i + if i = 0 then y - z else 0
  have hd : (t : ℤ) ∣ y - z :=
    Int.modEq_iff_dvd.mp ((trim_value l t u θ).symm.trans he)
  refine ⟨v, ?_, ?_, ?_⟩
  · have h1 : digitValue l (trim t θ) v = z + (y-z) := by
      simp [digitValue, z, v, add_mul, sum_add_distrib, ite_mul, hl0]
    rw [h1]
    ring
  · intro i
    refine (trim_mod _ _).trans ?_
    rw [Int.modEq_iff_dvd]
    simp only [v, w, add_sub_cancel_left]
    split
    · exact hd
    · exact dvd_zero _
  · intro i
    have hR0 : 0 < R := by omega
    have h1 : (w i).natAbs ≤ R^(k+5) :=
      ((trim_bound ht _).trans ht').trans (Nat.le_self_pow (by omega) _)
    have h2 : z.natAbs ≤ R^(k+5) :=
      (trim_size ht ht' hl hk u θ).trans (Nat.pow_le_pow_right hR0 (by omega))
    have h3 : (if i = 0 then y-z else 0).natAbs ≤ R^(k+5) + R^(k+5) := by
      split
      · exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hy h2)
      · simp
    refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add h1 h3).trans ?_)
    have h4 := Nat.pow_le_pow_left hR 2
    rw [show k+7=k+5+2 by omega, pow_add R (k+5) 2]
    calc
      _ ≤ R^(k+5) * 2^2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h4

end Erdos451.Rates.Arithmetic
