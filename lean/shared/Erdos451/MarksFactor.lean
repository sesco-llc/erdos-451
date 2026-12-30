module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reducing rational marks by polynomial maps

Three marks u < w < v determine a polynomial with zeros at u and v and
a stationary point at w. The repeated factors of the pulled back marks
are supported on the original marks. Counting the remaining factors gives
the exact loss in the radical inequality.
-/

noncomputable section

namespace Erdos451.Marks
open Polynomial

/-- Products of factors supported on the chosen marks. -/
def supported (A : Finset ℚ) : Submonoid ℚ[X] :=
  Submonoid.closure {p | ∃ a ∈ A, p = X - C a}

/-- One step of the reduction, with the factors and their degree identity. -/
structure Cover (A B : Finset ℚ) where
  P : ℚ[X]
  E : ℚ[X]
  W : ℚ[X]
  degree_ne : P.natDegree ≠ 0
  extra_ne : E ≠ 0
  repeated : W ∈ supported A
  pull : (∏ b ∈ B, (P - C b)) = W * ((∏ a ∈ A, (X - C a)) * E)
  count : E.natDegree + A.card + P.natDegree = B.card * P.natDegree + 1

lemma sub_ne_zero_of_degree {P : ℚ[X]} (hp : P.natDegree ≠ 0) (b : ℚ) :
    P - C b ≠ 0 := by
  intro h
  apply hp
  rw [← natDegree_sub_C (a := b), h, natDegree_zero]

private lemma assemble {A B : Finset ℚ} (P W H : ℚ[X]) (hp : P.natDegree ≠ 0)
    (hw : W ∈ supported A) (hd : W.natDegree + 1 = P.natDegree)
    (he : (∏ b ∈ B, (P - C b)) = W * H)
    (hz : ∀ t ∈ A, H.eval t = 0) : Nonempty (Cover A B) := by
  have hdiv : (∏ a ∈ A, (X - C a)) ∣ H := by
    refine Finset.prod_dvd_of_coprime ?_ fun t ht ↦ dvd_iff_isRoot.mpr (hz t ht)
    intro a _ b _ hab
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))
  obtain ⟨E, hE⟩ := hdiv
  rw [hE] at he
  have h0 : (∏ b ∈ B, (P - C b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ sub_ne_zero_of_degree hp b
  rw [he] at h0
  have hw0 := left_ne_zero_of_mul h0
  have he0 := right_ne_zero_of_mul h0
  have hE0 := right_ne_zero_of_mul he0
  refine ⟨⟨P, E, W, hp, hE0, hw, he, ?_⟩⟩
  have hc := congrArg natDegree he
  rw [natDegree_mul hw0 he0, natDegree_mul (left_ne_zero_of_mul he0) hE0,
      natDegree_prod _ _ (fun b _ ↦ sub_ne_zero_of_degree hp b),
      natDegree_prod _ _ (fun a _ ↦ X_sub_C_ne_zero a)] at hc
  simp only [natDegree_sub_C, natDegree_X, Finset.sum_const, smul_eq_mul, mul_one] at hc
  omega

/-- An affine change of coordinate sends a pair of marks to zero and one. -/
theorem pair_cover {A : Finset ℚ} (ha : A.card = 2) :
    Nonempty (Cover A {0, 1}) := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp ha
  let P : ℚ[X] := C (v-u)⁻¹ * (X - C u)
  have h : v-u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hd : P.natDegree = 1 := by
    rw [show P = _ from rfl, natDegree_C_mul (inv_ne_zero h), natDegree_X_sub_C]
  refine assemble P 1 _ (by omega) (one_mem _) (by simp [hd]) (one_mul _).symm ?_
  intro t ht
  rw [eval_prod]
  apply Finset.prod_eq_zero (i := P.eval t)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases ht with rfl|rfl
    · left
      simp [P]
    · right
      simp [P, h]
  · simp

private lemma middle_mark {A : Finset ℚ} (ha : 2 < A.card) :
    ∃ u ∈ A, ∃ w ∈ A, ∃ v ∈ A, u < w ∧ w < v := by
  have h : A.Nonempty := Finset.card_pos.mp (by omega)
  let u := A.min' h
  let v := A.max' h
  have hu : u ∈ A := A.min'_mem h
  have hv : v ∈ A := A.max'_mem h
  have he : 1 < (A.erase u).card := by rw [Finset.card_erase_of_mem hu]; omega
  obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne he v
  obtain ⟨hwu, hw⟩ := Finset.mem_erase.mp hw
  exact ⟨u, hu, w, hw, v, hv, lt_of_le_of_ne (A.min'_le w hw) hwu.symm,
    lt_of_le_of_ne (A.le_max' w hw) hwv⟩

private lemma exponents {u w v : ℚ} (hu : u < w) (hv : w < v) :
    ∃ m n : ℕ, ((m + 1 : ℕ) : ℚ) * (w - v) + ((n + 1 : ℕ) : ℚ) * (w - u) = 0 := by
  let q := (w - u) / (v - w)
  have hq : 0 < q := div_pos (sub_pos.mpr hu) (sub_pos.mpr hv)
  have hp := Rat.num_pos.mpr hq
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_pos.mpr hp.ne').ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero q.den_ne_zero
  refine ⟨m, n, ?_⟩
  rw [Nat.succ_eq_add_one] at hm hn
  rw [← hm, ← hn, ← Int.cast_natCast, Int.natAbs_of_nonneg hp.le, ← Rat.mul_den_eq_num]
  have hw : q * (v - w) = w - u := div_mul_cancel₀ _ (sub_ne_zero.mpr hv.ne')
  calc
    _ = (q.den : ℚ) * ((w - u) - q * (v - w)) := by ring
    _ = 0 := by rw [hw, sub_self, mul_zero]

private lemma double_root {P : ℚ[X]} {w : ℚ} (h : (derivative P).eval w = 0) :
    ∃ Q : ℚ[X], P - C (P.eval w) = (X - C w) * Q ∧ Q.eval w = 0 := by
  have hd : X - C w ∣ P - C (P.eval w) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨Q, hQ⟩ := hd
  have he := congrArg (fun f : ℚ[X] ↦ (derivative f).eval w) hQ
  simp only [derivative_sub, derivative_C, sub_zero, h, derivative_mul,
    derivative_X, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    sub_self, zero_mul, add_zero] at he
  exact ⟨Q, hQ, he.symm⟩

private def foldPoly (u v : ℚ) (m n : ℕ) : ℚ[X] :=
  (X - C u) ^ (m+1) * (X - C v) ^ (n+1)

private lemma stationary {u w v : ℚ} {m n : ℕ}
    (h : ((m + 1 : ℕ) : ℚ) * (w - v) + ((n + 1 : ℕ) : ℚ) * (w - u) = 0) :
    (derivative (foldPoly u v m n)).eval w = 0 := by
  simp only [foldPoly, derivative_mul, derivative_pow, derivative_X_sub_C,
    Nat.add_sub_cancel, mul_one, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  rw [pow_succ (w - v) n, pow_succ (w - u) m]
  calc
    _ = (w-u)^m * (w-v)^n *
        (((m + 1 : ℕ) : ℚ) * (w - v) + ((n + 1 : ℕ) : ℚ) * (w - u)) := by ring
    _ = 0 := by rw [h, mul_zero]

private lemma marked_quotient {P W H : ℚ[X]} {A B : Finset ℚ}
    (hB : B = A.image (fun t ↦ P.eval t))
    (he : (∏ b ∈ B, (P - C b)) = W * H)
    (hz : ∀ t ∈ A, W.eval t = 0 → H.eval t = 0) :
    ∀ t ∈ A, H.eval t = 0 := by
  intro t ht
  have hm : P.eval t ∈ B := hB ▸ Finset.mem_image_of_mem _ ht
  have h : (W * H).eval t = 0 := by
    rw [← he, eval_prod]
    exact Finset.prod_eq_zero hm (by simp)
  rw [eval_mul] at h
  exact (mul_eq_zero.mp h).elim (hz t ht) id

/-- When there are at least three marks, a map with both critical values
in the image reduces the number of marks. -/
theorem shrink_cover {A : Finset ℚ} (ha : 2 < A.card) :
    ∃ B : Finset ℚ, 2 ≤ B.card ∧ B.card < A.card ∧ Nonempty (Cover A B) := by
  obtain ⟨u, hu, w, hw, v, hv, huw, hwv⟩ := middle_mark ha
  obtain ⟨m, n, hmn⟩ := exponents huw hwv
  let P := foldPoly u v m n
  let B := A.image fun t ↦ P.eval t
  have hpu : P.eval u = 0 := by simp [P, foldPoly]
  have hpv : P.eval v = 0 := by simp [P, foldPoly]
  have hpw : P.eval w ≠ 0 := by
    simp only [P, foldPoly, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr huw.ne'))
      (pow_ne_zero _ (sub_ne_zero.mpr hwv.ne))
  have h0 : 0 ∈ B := hpu ▸ Finset.mem_image_of_mem (fun t ↦ P.eval t) hu
  have h1 : P.eval w ∈ B := Finset.mem_image_of_mem _ hw
  have hsmall : B.card < A.card := by
    apply lt_of_le_of_ne Finset.card_image_le
    intro he
    exact (huw.trans hwv).ne (Finset.card_image_iff.mp he hu hv (hpu.trans hpv.symm))
  refine ⟨B, Finset.one_lt_card.mpr ⟨_, h1, _, h0, hpw⟩, hsmall, ?_⟩
  obtain ⟨Q, hQ, hQw⟩ := double_root (stationary hmn)
  change P - C (P.eval w) = (X - C w) * Q at hQ
  let W : ℚ[X] := (X-C u)^m * (X-C v)^n * (X-C w)
  let R := ∏ t ∈ (B.erase 0).erase (P.eval w), (P - C t)
  let H : ℚ[X] := (X-C u) * (X-C v) * Q * R
  have he : (∏ b ∈ B, (P - C b)) = W * H := by
    rw [← Finset.mul_prod_erase B _ h0,
      ← Finset.mul_prod_erase (B.erase 0) _ (Finset.mem_erase.mpr ⟨hpw, h1⟩),
      hQ, map_zero, sub_zero]
    change P * ((X - C w) * Q * R) = W * H
    unfold W H P foldPoly
    rw [pow_succ (X - C u) m, pow_succ (X - C v) n]
    ring
  have hd : P.natDegree = (m+1) + (n+1) := by
    unfold P foldPoly
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero u)) (pow_ne_zero _ (X_sub_C_ne_zero v))]
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
  refine assemble P W H (by omega) ?_ ?_ he (marked_quotient (A := A) rfl he ?_)
  · have hh : ∀ x ∈ A, X - C x ∈ supported A :=
      fun x hx ↦ Submonoid.subset_closure ⟨x, hx, rfl⟩
    exact mul_mem (mul_mem (pow_mem (hh u hu) _) (pow_mem (hh v hv) _)) (hh w hw)
  · have hU := pow_ne_zero m (X_sub_C_ne_zero u)
    have hV := pow_ne_zero n (X_sub_C_ne_zero v)
    unfold W
    rw [natDegree_mul (mul_ne_zero hU hV) (X_sub_C_ne_zero w),
      natDegree_mul hU hV, natDegree_pow, natDegree_pow, natDegree_X_sub_C,
      natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one, hd]
    omega
  · intro t _ ht
    by_cases htu : t = u
    · simp [H, htu]
    by_cases htv : t = v
    · simp [H, htv]
    by_cases htw : t = w
    · simp [H, htw, hQw]
    simp only [W, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at ht
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr htu))
      (pow_ne_zero _ (sub_ne_zero.mpr htv))) (sub_ne_zero.mpr htw) ht).elim

end Erdos451.Marks
