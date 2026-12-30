module

public import Erdos451.Rates.Directions
public import Erdos451.Rates.Encoding
public import Erdos451.Rates.Rows

/-!
# Arithmetic at up to k directions

Here k is the digit budget of the one-target criterion.
The original result uses the smaller Witt length as a cap.
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Wide
open Arithmetic OAI.NumberTheory.ABC.Effective Real Finset MvPolynomial

def LabelSupply : Prop :=
 ∀ {P : Params} {m B r : ℕ} {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
   {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
   {s : Finset ℕ} {c : ℕ → ℕ} {S : Finset ℤ},
   2 ≤ m → 1 ≤ B → 2 ≤ r → m ≤ P.s → B ≤ P.k → r ≤ P.s → Fintype.card β ≤ P.k →
   (∀ b i, (a b i).natAbs ≤ B) → (∀ b, a b (j b) ≠ 0) →
   (∀ h : Fin r → ℤ, h ≠ 0 → (∀ i, (h i).natAbs ≤ B) → ∃ b, a b = h) →
   F ≠ 0 → (F.totalDegree : ℝ) ≤ P.X →
   F.totalDegree + r^2 * (2*B+1)^2 < S.card →
   (∀ p ∈ s, Nat.Prime p) →
   (∀ z ∈ S, ∀ p ∈ s, ∃ h : ℤ, h.natAbs ≤ B ∧ z ≡ (c p : ℤ) * h [ZMOD (p : ℤ)]) →
   (∀ z ∈ S, |(z : ℝ)| ≤ ((∏ p ∈ s, p : ℕ) : ℝ) ^ (1 - 1 / (m : ℝ))) →
   P.H = (1 - 1 / (2*(m : ℝ))) * Real.log ((∏ p ∈ s, p : ℕ) : ℝ) →
   Nonempty (Labels P m r β a j F)


section
variable (P : Params)
lemma degree_room (ℓ : P.primes) {m r d : ℕ} (hm : m ≤ P.k)
    (hr : r ≤ P.s) (hd : (d : ℝ) ≤ P.X) :
    d + r^2 * (2*m+1)^2 < ℓ.val^(P.s+1) := by
  have hm' := hm
  have hr' := hr.trans (k_nat P)
  have hk : 10000 ≤ P.k := by exact_mod_cast k10000 P
  have h1 : r^2 * (2*m+1)^2 < P.k^6 := by
    calc
      _ ≤ P.k^2 * (3*P.k)^2 := by
        have hh : 2*m+1 ≤ 3*P.k := by omega
        gcongr
      _ = 9 * P.k^4 := by ring
      _ < P.k^2 * P.k^4 := by
        have h2 : 9 < P.k^2 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by decide) _)
        exact Nat.mul_lt_mul_of_pos_right h2 (pow_pos (NeZero.pos P.k) _)
      _ = P.k^6 := by ring
  have h2 : ((r^2 * (2*m+1)^2 : ℕ) : ℝ) < P.X :=
    lt_of_lt_of_le (by exact_mod_cast h1) (k_six P)
  have h3 : 2 ≤ P.X := by linarith only [k10000 P,P.k_le_X]
  have h4 : (d : ℝ) + ((r^2 * (2*m+1)^2 : ℕ) : ℝ) < ℓ.val := by
    calc
      _ < P.X + P.X := add_lt_add_of_le_of_lt hd h2
      _ ≤ P.X ^ 2 := by nlinarith
      _ ≤ P.X ^ 50 := pow_le_pow_right₀ P.one_le_X (by decide)
      _ ≤ P.H ^ 50 := by have := P.X_le_H; have := P.X_pos; gcongr
      _ ≤ _ := P.prime_lo ℓ
  exact lt_of_lt_of_le (by exact_mod_cast h4)
    (Nat.le_self_pow (by omega : P.s+1 ≠ 0) ℓ.val)

lemma target_height {m B : ℕ} (hm : 2 ≤ m) (hB : 1 ≤ B) (hms : m ≤ P.s) (hBs : B ≤ P.k)
    {R : ℝ} (hR : 0 < R) (h : P.H = (1 - 1 / (2*(m : ℝ))) * log R) :
    2*(B : ℝ)*R^(1 - 1 / (m : ℝ)) ≤ exp (P.H - 2*(P.H/P.k)) := by
  have hm0 : 0 < (m : ℝ) := by positivity
  have hk0 := P.k_pos
  have hm' : (m : ℝ) ≤ P.s := by exact_mod_cast hms
  have hmk : 8*(m : ℝ) ≤ P.k := by linarith only [scale_gap P, hm', hm0]
  have hB0 : 0 < (B : ℝ) := by positivity
  have hBk : (B : ℝ) ≤ P.k := by exact_mod_cast hBs
  have hmk2 : 8 * (m : ℝ) * B ≤ P.H := by
    calc
      _ = (8*m) * (B : ℝ) := by ring
      _ ≤ (P.k : ℝ) * P.k := by gcongr
      _ = (P.k : ℝ)^2 := (sq _).symm
      _ ≤ (P.k : ℝ)^6 := pow_le_pow_right₀ P.one_le_k (by decide)
      _ ≤ _ := (k_six P).trans P.X_le_H
  have hlog0 : 0 < log R := pos_of_mul_pos_right (h ▸ P.H_pos)
    (by have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
  have hle : P.H ≤ log R := by
    rw [h]
    exact mul_le_of_le_one_left hlog0.le (sub_le_self _ (by positivity))
  have h1 : 2 * (B : ℝ) ≤ log R / (4*m) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hmk2, hle]
  have h2 : 2 * (P.H / (P.k : ℝ)) ≤ log R / (4*m) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hk0 (by positivity)).mpr
    have h0 := mul_le_mul_of_nonneg_right hmk hlog0.le
    linarith only [h0,mul_le_mul_of_nonneg_right hle hm0.le]
  have h3 : log (2*B : ℝ) ≤ log R / (4*m) :=
    (Real.log_le_self (by positivity)).trans h1
  rw [Real.rpow_def_of_pos hR, ← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have h4 : P.H = log R * (1 - 1 / (m : ℝ)) + 2 * (log R / (4*m)) := by
    rw [h]
    field_simp
    ring
  linarith only [h2,h3,h4]


end

variable {β : Type} {r m : ℕ} {P : Params} {j : β → Fin r}
  {s : Finset ℕ} {a : β → Fin r → ℤ} {x : Fin r → ℤ}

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
    (hms : m ≤ P.s) (hBs : B ≤ P.k) (ha : ∀ b i, (a b i).natAbs ≤ B) (hj : ∀ b, a b (j b) ≠ 0)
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
    · simpa only [original, Arithmetic.read, schedule, Int.natAbs_natCast] using h1 b
    · simp only [original, Arithmetic.read, schedule]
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
    ∀ u, (Arithmetic.read j x G Q u).natAbs ≤ R^(k+5) := by
  have hR0 : 0 < R := by omega
  have hh (b) (i t) : (a b i * x t).natAbs ≤ R^(k+3) := by
    rw [Int.natAbs_mul, pow_succ' R (k+2)]
    exact Nat.mul_le_mul ((ha b i).trans hm) (hx t)
  rintro ⟨b,_|i⟩
  · simp only [Arithmetic.read, Int.natAbs_natCast]
    exact (hG' b).trans (Nat.le_self_pow (by omega) _)
  · simp only [Arithmetic.read]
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
    (hms : m ≤ P.k) (hrs : r ≤ P.s) (hb : Fintype.card β ≤ P.k)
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
  refine ⟨y,Arithmetic.read j y (fun b => (z b).value) Q,hF,hsep,relation he,?_,?_⟩
  · rintro ⟨b,_|i⟩
    · exact (z b).congr
    · simp only [original, Arithmetic.read]
      split
      · exact (hy i).of_dvd (Int.natCast_dvd_natCast.mpr
          (pow_dvd_pow ℓ.val (Nat.le_succ P.s)))
      · exact hc b i
  · refine local_value_bound (cap_two P ℓ)
      (hms.trans (cap_large P ℓ)) ha
      (fun b => (z b).positive) (fun b => (z b).bound) he ?_
    intro i
    exact (hbound i).trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) (cap_two P ℓ))
      (Nat.add_le_add_right hb 2))

/-- Supply all arithmetic labels from a sufficiently large residue cluster. -/
theorem label_supply : LabelSupply := by
  intro P m B r β _ _ _ a j F s c S hm hB hr hms hBs hrs hb ha hj hall hf hd hsize hs hz hx hH
  obtain ⟨x,hxS,hxF,hsep⟩ := choose_point (m := B) hf (S := fun _ => S)
    (fun _ => by simpa only [Fintype.card_fin] using hsize)
  obtain ⟨w⟩ := assign (j := j) (c := c) hall hs (fun i => hz _ (hxS i))
  have hR : 0 < ((∏ p ∈ s, p : ℕ) : ℝ) := by
    exact_mod_cast (prod_pos (s := s) (f := id) (fun p hp => (hs p hp).pos))
  obtain ⟨l,hl,hk,hk',ht⟩ := lengths w hm hB hr hms hBs ha hj hsep hR hH
    (fun i => hx _ (hxS i))
  choose z v hzF _hsep hrel hc hbound using replacement w hBs hrs hb ha hf hd
  let y := fun t : P.Label => Option.elim t x z
  let val := fun t : P.Label => Option.elim t (original w) v
  have hlen (u) : l u ≤ P.k := by
    obtain ⟨b,_|i⟩ := u
    · exact hk' b
    · exact (Nat.le_add_right _ _).trans (hk b i)
  obtain ⟨E⟩ := encode (P := P) (v := val) hl hlen ht hc hbound
  refine ⟨{
    nonzero := hj
    y := y
    avoids := ?_
    len := l
    len_pos := hl
    len_bound := hk
    core_len := hk'
    radix := E.radix
    digit := E.digit
    radix_height := E.radix_height
    digit_height := E.digit_height
    radix_small := E.radix_small
    digit_small := E.digit_small
    radix_congr := E.radix_congr
    digit_congr := E.digit_congr
    G := w.core
    positive := w.positive
    coprime := w.coprime
    saving := ?_
    recovers := ?_
    relation := ?_
  }⟩
  · rintro (_|ℓ)
    · exact hxF
    · exact hzF ℓ
  · have hsum : (∑ b, log (w.core b : ℝ)) = log ((∏ p ∈ s, p : ℕ) : ℝ) := by
      rw [← Real.log_prod (fun b _ => (Nat.cast_ne_zero.mpr (w.positive b).ne')),
        ← Nat.cast_prod]
      exact congrArg (fun n : ℕ => log (n : ℝ)) w.total
    rw [hsum]
    exact mass_saving P hm (log_natCast_nonneg _) hH
  · intro b
    exact E.value none (b,none)
  · intro t b i
    simp only [E.value]
    cases t with
    | none => exact first_relation w b i
    | some ℓ => exact hrel ℓ b i

end Erdos451.Rates.Wide
