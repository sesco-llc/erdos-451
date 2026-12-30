module

public import Erdos451.Interface
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Heights under a polynomial on the rational line

Clearing a common denominator gives an upper bound for
`P(x)y + Q(x)`. Dividing a power of `X` by a nonconstant polynomial
then gives the matching lower bound without a local height calculation.
-/

noncomputable section

namespace Erdos451.Marks
open Polynomial

private def size (z : ℚ) : ℕ := max z.num.natAbs z.den

private lemma den_le (z : ℚ) : z.den ≤ size z := le_max_right _ _

private lemma num_le (z : ℚ) : z.num.natAbs ≤ size z := le_max_left _ _

private lemma size_pos (z : ℚ) : 0 < size z := z.den_pos.trans_le (den_le z)

lemma qHeight_nonneg (z : ℚ) : 0 ≤ qHeight z :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ size z from size_pos z))

private lemma size_le {z : ℚ} {D : ℕ} {N : ℤ} (hD : 0 < D)
    (he : z * (D : ℚ) = (N : ℚ)) : size z ≤ max N.natAbs D := by
  have hd : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have h : z = Rat.divInt N (D : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
    exact (eq_div_iff (by exact_mod_cast hD.ne')).mpr he
  obtain ⟨c, hc, hd'⟩ := Rat.num_den_mk hd h
  have hc0 : 0 < c.natAbs := Int.natAbs_pos.mpr (left_ne_zero_of_mul (hd' ▸ hd))
  apply max_le_max
  · rw [hc, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ hc0
  · have heq := congrArg Int.natAbs hd'
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at heq
    exact (Nat.le_mul_of_pos_left _ hc0).trans_eq heq.symm

private def Scaled (n : ℕ) (f : ℚ → ℚ) : Prop :=
  ∃ d c : ℕ, 0 < d ∧ ∀ z : ℚ, ∃ N : ℤ,
    f z * d * (z.den : ℚ) ^ n = N ∧ N.natAbs ≤ c * size z ^ n

private lemma scaled_add {n : ℕ} (f g : ℚ → ℚ) (hf : Scaled n f) (hg : Scaled n g) :
    Scaled n (f + g) := by
  obtain ⟨d, c, hd, hf⟩ := hf
  obtain ⟨e, b, he, hg⟩ := hg
  refine ⟨d * e, c * e + b * d, Nat.mul_pos hd he, fun z ↦ ?_⟩
  obtain ⟨N, hn, hN⟩ := hf z
  obtain ⟨M, hm, hM⟩ := hg z
  refine ⟨N * e + M * d, ?_, ?_⟩
  · simp only [Pi.add_apply, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ← hn, ← hm]
    ring
  · apply (Int.natAbs_add_le _ _).trans
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    refine (Nat.add_le_add (Nat.mul_le_mul_right e hN) (Nat.mul_le_mul_right d hM)).trans_eq ?_
    ring

private lemma scaled_monomial {i n : ℕ} (hi : i ≤ n) (a : ℚ) :
    Scaled n (fun z ↦ a * z ^ i) := by
  refine ⟨a.den, a.num.natAbs, a.den_pos, fun z ↦
    ⟨a.num * z.num ^ i * (z.den : ℤ) ^ (n - i), ?_, ?_⟩⟩
  · simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← Rat.mul_den_eq_num]
    conv_lhs => rhs; rw [← Nat.add_sub_of_le hi, pow_add]
    rw [mul_pow]
    ring
  · simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left (num_le z) i)
      (Nat.pow_le_pow_left (den_le z) (n - i))).trans_eq (by rw [← pow_add, Nat.add_sub_of_le hi])

private lemma scaled_eval {n : ℕ} (P : ℚ[X]) (hp : P.natDegree ≤ n) :
    Scaled n (fun z ↦ P.eval z) := by
  have he : (fun z ↦ P.eval z) =
      ∑ i ∈ Finset.range (n+1), (fun z : ℚ ↦ P.coeff i * z ^ i) := by
    funext z
    rw [Finset.sum_apply, eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  rw [he]
  refine Finset.sum_induction _ _ scaled_add ?_ fun i hi ↦ ?_
  · exact ⟨1, 0, Nat.one_pos, fun z ↦ ⟨0, by simp⟩⟩
  · exact scaled_monomial (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _

private lemma eval_linear_size {n : ℕ} (P Q : ℚ[X])
    (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ n) :
    ∃ c : ℕ, 0 < c ∧ ∀ x y : ℚ,
      size (P.eval x * y + Q.eval x) ≤ c * size x ^ n * size y := by
  obtain ⟨d, c, hd, hf⟩ := scaled_eval P hp
  obtain ⟨e, b, he, hg⟩ := scaled_eval Q hq
  refine ⟨c * e + b * d + d * e, Nat.add_pos_right _ (Nat.mul_pos hd he), fun x y ↦ ?_⟩
  obtain ⟨N, hn, hN⟩ := hf x
  obtain ⟨M, hm, hM⟩ := hg x
  let D := d * e * x.den ^ n * y.den
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd he)
    (Nat.pow_pos x.den_pos)) y.den_pos
  refine (size_le (N := N * e * y.num + M * d * y.den) hD ?_).trans ?_
  · unfold D
    simp only [Nat.cast_mul, Nat.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ← hn, ← hm, ← Rat.mul_den_eq_num]
    ring
  · apply max_le
    · apply (Int.natAbs_add_le _ _).trans
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      refine (Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul_right e hN) (num_le y))
        (Nat.mul_le_mul (Nat.mul_le_mul_right d hM) (den_le y))).trans ?_
      rw [add_mul (c * e + b * d) (d * e), add_mul (_ * size x ^ n) (_ * size x ^ n)]
      apply le_trans _ (Nat.le_add_right _ _)
      exact le_of_eq (by ring)
    · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_left _ _)
        (Nat.pow_le_pow_left (den_le x) n)) (den_le y)

private lemma eval_linear_height {n : ℕ} (P Q : ℚ[X])
    (hp : P.natDegree ≤ n) (hq : Q.natDegree ≤ n) :
    ∃ c : ℝ, ∀ x y : ℚ,
      qHeight (P.eval x * y + Q.eval x) ≤ n * qHeight x + qHeight y + c := by
  obtain ⟨d, hd, h⟩ := eval_linear_size P Q hp hq
  refine ⟨Real.log d, fun x y ↦ ?_⟩
  have hh := Real.log_le_log (Nat.cast_pos.mpr (size_pos _))
    (Nat.cast_le (α := ℝ) |>.mpr (h x y))
  have hx : (0 : ℝ) < size x := Nat.cast_pos.mpr (size_pos x)
  have hy : (0 : ℝ) < size y := Nat.cast_pos.mpr (size_pos y)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) hy.ne',
    Real.log_mul hd'.ne' (by positivity), Real.log_pow] at hh
  unfold qHeight
  unfold size at hh
  exact hh.trans_eq (by ring)

/-- Upper height estimate with the exact degree as coefficient. -/
theorem eval_height_upper (P : ℚ[X]) :
    ∃ c : ℝ, ∀ x : ℚ, qHeight (P.eval x) ≤ P.natDegree * qHeight x + c := by
  obtain ⟨c, h⟩ := eval_linear_height 0 P (by simp) le_rfl
  refine ⟨qHeight 0 + c, fun x ↦ ?_⟩
  simpa only [eval_zero, zero_mul, zero_add, add_assoc] using h x 0

private lemma qHeight_pow (x : ℚ) (n : ℕ) :
    qHeight (x ^ n) = n * qHeight x := by
  unfold qHeight
  rw [Rat.num_pow, Rat.den_pow, Int.natAbs_pow, ← Real.log_pow, ← Nat.cast_pow]
  rcases le_total x.num.natAbs x.den with h|h
  · rw [max_eq_right h, max_eq_right (Nat.pow_le_pow_left h n)]
  · rw [max_eq_left h, max_eq_left (Nat.pow_le_pow_left h n)]

/-- Lower height estimate from the quotient and remainder of a power of X. -/
theorem eval_height_lower (P : ℚ[X]) (hp : P.natDegree ≠ 0) :
    ∃ c : ℝ, ∀ x : ℚ, P.natDegree * qHeight x ≤ qHeight (P.eval x) + c := by
  let T : ℚ[X] := X ^ (2 * P.natDegree)
  have hmod := natDegree_mod_lt T hp
  have hdiv : (T / P).natDegree ≤ P.natDegree := by
    by_cases hq : T / P = 0
    · simp [hq]
    have hp' : P ≠ 0 := by rintro rfl; simp at hp
    have he : T - T % P = P * (T / P) :=
      sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod T P).symm
    have ht : T.natDegree = 2 * P.natDegree := natDegree_X_pow _
    have hb := natDegree_sub_le T (T % P)
    rw [he, natDegree_mul hp' hq, ht] at hb
    omega
  obtain ⟨c, h⟩ := eval_linear_height (T / P) (T % P) hdiv hmod.le
  refine ⟨c, fun x ↦ ?_⟩
  have hz := h x (P.eval x)
  rw [mul_comm ((T / P).eval x), ← eval_mul, ← eval_add, EuclideanDomain.div_add_mod] at hz
  unfold T at hz
  rw [eval_pow, eval_X, qHeight_pow, Nat.cast_mul, Nat.cast_ofNat] at hz
  linarith

/-- Polynomial evaluation introduces denominator primes from a fixed finite
set and from the denominator of the argument. -/
theorem eval_den_dvd (P : ℚ[X]) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : ℚ, (P.eval x).den ∣ d * x.den ^ P.natDegree := by
  obtain ⟨d, _, hd, h⟩ := scaled_eval P le_rfl
  refine ⟨d, hd, fun x ↦ ?_⟩
  obtain ⟨N, hn, _⟩ := h x
  have hpos : 0 < d * x.den ^ P.natDegree := Nat.mul_pos hd (Nat.pow_pos x.den_pos)
  have he : P.eval x = Rat.divInt N ((d * x.den ^ P.natDegree : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
    apply (eq_div_iff (by exact_mod_cast hpos.ne')).mpr
    rw [Nat.cast_mul, Nat.cast_pow, ← mul_assoc, hn]
  rw [he]
  exact Int.ofNat_dvd.mp (Rat.den_dvd _ _)

end Erdos451.Marks
