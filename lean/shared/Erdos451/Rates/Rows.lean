module

public import Erdos451.Rates.Lengths
public import Erdos451.Rates.Grid

/-!
# Values read by each family of linear forms
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Arithmetic
open Finset MvPolynomial Real OAI.NumberTheory.ABC.Effective

variable {β : Type} {r m : ℕ} {P : Params} {j : β → Fin r}
  {s : Finset ℕ} {a : β → Fin r → ℤ} {x : Fin r → ℤ}

def read (j : β → Fin r) (x : Fin r → ℤ) (G : β → ℕ) (Q : β → Fin r → ℤ) :
    β × Option (Fin r) → ℤ
  | (b, none) => G b
  | (b, some i) => if i = j b then x i else Q b i

def Relation (a : β → Fin r → ℤ) (j : β → Fin r)
    (x : Fin r → ℤ) (v : β × Option (Fin r) → ℤ) : Prop :=
  ∀ b i, v (b, some i) * (if i = j b then 1 else v (b, none)) =
    if i = j b then x i else a b (j b) * x i - a b i * x (j b)

lemma relation {G : β → ℕ} {Q : β → Fin r → ℤ}
    (he : ∀ b i, Q b i * (G b : ℤ) = form (a b) (j b) x i) :
    Relation a j x (read j x G Q) := by
  intro b i
  by_cases h : i = j b
  · simp [read,h]
  · simpa [read,h,form] using he b i

def original (w : Assignment s a j x) : β × Option (Fin r) → ℤ :=
  read j x w.core w.quotient

lemma first_relation (w : Assignment s a j x) : Relation a j x (original w) :=
  relation w.exact_division

def schedule (j : β → Fin r) (k : ℕ) (l : β → ℕ) : β × Option (Fin r) → ℕ
  | (b, none) => l b
  | (b, some i) => if i = j b then k else k - l b

private theorem form_bound {T : ℝ} (a : Fin r → ℤ) (j i : Fin r)
    (ha : ∀ k, (a k).natAbs ≤ m) (hx : ∀ k, |(x k : ℝ)| ≤ T) :
    ((form a j x i).natAbs : ℝ) ≤ 2*(m : ℝ)*T := by
  have ha' (k) : |(a k : ℝ)| ≤ m := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast ha k
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, form,
    Int.cast_sub, Int.cast_mul, Int.cast_mul]
  have hT := (abs_nonneg _).trans (hx i)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ m*T + m*T := by gcongr <;> first | exact ha' _ | exact hx _
    _ = _ := by ring

theorem lengths {B : ℕ} (w : Assignment s a j x) (hm : 2 ≤ m) (hB : 1 ≤ B) (hr : 2 ≤ r)
    (hms : m ≤ P.s) (hBs : B ≤ P.s) (ha : ∀ b i, (a b i).natAbs ≤ B) (hj : ∀ b, a b (j b) ≠ 0)
    (hsep : Separated B x) {R : ℝ} (hR : 0 < R)
    (h : P.H = (1 - 1 / (2*(m : ℝ))) * log R)
    (hx : ∀ i, |(x i : ℝ)| ≤ R^(1 - 1/(m : ℝ))) :
    ∃ l : β × Option (Fin r) → ℕ, (∀ u, 0 < l u) ∧
      (∀ b i, l (b, some i) + (if i = j b then 0 else l (b, none)) ≤ P.k) ∧
      (∀ b, l (b, none) ≤ P.k) ∧ ∀ u, (original w u).natAbs < base P ^ l u := by
  have ht := target_height P hm hB hms hBs hR h
  have hform (b i) : ((form (a b) (j b) x i).natAbs : ℝ) ≤ target P :=
    (form_bound (a b) (j b) i (ha b) hx).trans ht
  have hcore (b) : (w.core b : ℝ) ≤ target P := by
    obtain ⟨i, hi⟩ := w.core_le hr hsep ha hj b
    exact (Nat.cast_le.mpr hi).trans (hform b i)
  choose l hl hk h1 h2 using fun b => split_digits P (w.positive b) (hcore b)
  refine ⟨schedule j P.k l, ?_, ?_, fun b => (hk b).le, ?_⟩
  · rintro ⟨b,_|i⟩
    · exact hl b
    · simp only [schedule]
      split
      · exact NeZero.pos _
      · exact Nat.sub_pos_of_lt (hk b)
  · intro b i
    simp only [schedule]
    split
    · simp
    · exact (Nat.sub_add_cancel (hk b).le).le
  · rintro ⟨b,_|i⟩
    · simpa only [original, read, schedule, Int.natAbs_natCast] using h1 b
    · simp only [original, read, schedule]
      split
      · apply all_digits
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        have h1 : (1 : ℝ) ≤ 2*B := by exact_mod_cast (show 1 ≤ 2*B by omega)
        exact (hx i).trans ((le_mul_of_one_le_left (Real.rpow_pos_of_pos hR _).le h1).trans ht)
      · apply h2 b
        have he := congrArg Int.natAbs (w.exact_division b i)
        rw [Int.natAbs_mul, Int.natAbs_natCast] at he
        rw [he]
        exact hform b i

private lemma local_value_bound {R k : ℕ} (hR : 2 ≤ R) (hm : m ≤ R)
    (ha : ∀ b i, (a b i).natAbs ≤ m)
    {G : β → ℕ} {Q : β → Fin r → ℤ}
    (hG : ∀ b, 0 < G b) (hG' : ∀ b, G b ≤ R)
    (he : ∀ b i, Q b i * (G b : ℤ) = form (a b) (j b) x i)
    (hx : ∀ i, (x i).natAbs ≤ R^(k+2)) :
    ∀ u, (read j x G Q u).natAbs ≤ R^(k+5) := by
  have hR0 : 0 < R := by omega
  have hh (b) (i t) : (a b i * x t).natAbs ≤ R^(k+3) := by
    rw [Int.natAbs_mul, pow_succ' R (k+2)]
    exact Nat.mul_le_mul ((ha b i).trans hm) (hx t)
  rintro ⟨b,_|i⟩
  · simp only [read, Int.natAbs_natCast]
    exact (hG' b).trans (Nat.le_self_pow (by omega) _)
  · simp only [read]
    split
    · exact (hx i).trans (Nat.pow_le_pow_right hR0 (by omega))
    have he' := congrArg Int.natAbs (he b i)
    rw [Int.natAbs_mul, Int.natAbs_natCast, form] at he'
    refine (Nat.le_mul_of_pos_right _ (hG b)).trans ?_
    rw [he']
    refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (hh _ _ _) (hh _ _ _)).trans ?_)
    calc
      _ = 2 * R^(k+3) := by ring
      _ ≤ R * R^(k+3) := Nat.mul_le_mul_right _ hR
      _ = R^(k+4) := (pow_succ' R (k+3)).symm
      _ ≤ R^(k+5) := Nat.pow_le_pow_right hR0 (by omega)

theorem replacement [Fintype β] (w : Assignment s a j x)
    (hms : m ≤ P.s) (hrs : r ≤ P.s) (hb : Fintype.card β ≤ P.s)
    (ha : ∀ b i, (a b i).natAbs ≤ m)
    {F : MvPolynomial (Fin r) ℚ} (hf : F ≠ 0) (hd : (F.totalDegree : ℝ) ≤ P.X)
    (ℓ : P.primes) :
    ∃ (y : Fin r → ℤ) (v : β × Option (Fin r) → ℤ),
      eval (fun i => (y i : ℚ)) F ≠ 0 ∧ Separated m y ∧ Relation a j y v ∧
      (∀ u, original w u ≡ v u [ZMOD (↑(ℓ.val^P.s) : ℤ)]) ∧
      ∀ u, (v u).natAbs ≤ (cap P ℓ)^(P.k+5) := by
  let z : ∀ b, LocalCore ℓ.val P.s (w.core b) :=
    fun b => Classical.choice (small_core (P.prime ℓ) (NeZero.pos P.s) (w.prime b))
  obtain ⟨y, hF, hsep, hy, hdiv, hbound⟩ := replace_point (P.prime ℓ) z x hf
    (degree_room P ℓ hms hrs hd)
  have hQ (b i) : ∃ q : ℤ, q * ((z b).value : ℤ) = form (a b) (j b) y i ∧
      w.quotient b i ≡ q [ZMOD (↑(ℓ.val^P.s) : ℤ)] := by
    refine (z b).division ?_ (form_dvd _ _ (hdiv b))
    rw [w.exact_division]
    exact form_mod _ _ hy
  choose Q he hc using hQ
  refine ⟨y,read j y (fun b => (z b).value) Q,hF,hsep,relation he,?_,?_⟩
  · rintro ⟨b,_|i⟩
    · exact (z b).congr
    · simp only [original, read]
      split
      · exact (hy i).of_dvd (Int.natCast_dvd_natCast.mpr
          (pow_dvd_pow ℓ.val (Nat.le_succ P.s)))
      · exact hc b i
  · refine local_value_bound (cap_two P ℓ)
      (hms.trans ((k_nat P).trans (cap_large P ℓ))) ha
      (fun b => (z b).positive) (fun b => (z b).bound) he ?_
    intro i
    exact (hbound i).trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) (cap_two P ℓ))
      (Nat.add_le_add_right (hb.trans (k_nat P)) 2))

end Erdos451.Rates.Arithmetic
