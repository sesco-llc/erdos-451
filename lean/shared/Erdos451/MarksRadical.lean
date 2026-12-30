module

public import Erdos451.MarksFactor
public import Erdos451.MarksHeight

@[expose] public section

/-!
# Counting prime divisors after a change of variable

The primes at infinity and at the original finite marks are counted once
per tuple. Every other prime comes from fixed denominators or the values
of the extra polynomial in a cover.
-/

noncomputable section
namespace Erdos451.Marks
open Polynomial

private def Safe (p : ℕ) (z : ℚ) : Prop := ¬p ∣ z.den
private def Clear (p : ℕ) (z : ℚ) : Prop := ¬p ∣ z.num.natAbs

variable {p : ℕ} {x y : ℚ}

private lemma safe_mul (hp : p.Prime) (hx : Safe p x) (hy : Safe p y) : Safe p (x*y) :=
  fun h ↦ (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy

private lemma safe_sub (hp : p.Prime) (hx : Safe p x) (hy : Safe p y) : Safe p (x-y) :=
  fun h ↦ (hp.dvd_mul.mp (h.trans (Rat.sub_den_dvd x y))).elim hx hy

private lemma clear_mul (hp : p.Prime) (hx : Clear p x) (hy : Clear p y) : Clear p (x*y) := by
  intro h
  have hd : p ∣ (x.num * y.num).natAbs := by
    rw [Rat.num_mul_num_eq_num_mul_gcd, Int.natAbs_mul]
    exact h.trans (Nat.dvd_mul_right _ _)
  rw [Int.natAbs_mul] at hd
  exact (hp.dvd_mul.mp hd).elim hx hy

private lemma clear_left (hp : p.Prime) (hx : Safe p x) (hy : Safe p y)
    (hc : Clear p (x * y)) : Clear p x := by
  intro h
  have he := congrArg Int.natAbs (Rat.mul_num_den' x y)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at he
  have hd : p ∣ (x*y).num.natAbs * x.den * y.den := by
    rw [he]
    exact (h.trans (Nat.dvd_mul_right _ _)).trans (Nat.dvd_mul_right _ _)
  exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right hy)).elim hc hx

private lemma mark_iff (hp : p.Prime) (hx : Safe p x) (hy : Safe p y) (hne : x ≠ y) :
    p ∈ markFactors y x ↔ p ∣ (x-y).num.natAbs := by
  have he := congrArg Int.natAbs (Rat.sub_num_den' x y)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at he
  have hh : (x.num * (y.den : ℤ) - y.num * (x.den : ℤ)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (mt Rat.eq_iff_mul_eq_mul.mpr hne))
  rw [markFactors, Nat.mem_primeFactors_of_ne_zero hh, and_iff_right hp]
  constructor
  · intro h
    have hd : p ∣ (x-y).num.natAbs * x.den * y.den := by
      rw [he]
      exact h.trans (Nat.dvd_mul_right _ _)
    exact (hp.dvd_mul.mp ((hp.dvd_mul.mp hd).resolve_right hy)).resolve_right hx
  · intro h
    have hd := (h.trans (Nat.dvd_mul_right _ x.den)).trans (Nat.dvd_mul_right _ y.den)
    rw [he] at hd
    exact (hp.dvd_mul.mp hd).resolve_right (safe_sub hp hx hy)

private lemma safe_prod (hp : p.Prime) (A : Finset ℚ) (f : ℚ → ℚ)
    (h : ∀ a ∈ A, Safe p (f a)) : Safe p (∏ a ∈ A, f a) := by
  refine Finset.prod_induction f (Safe p) (fun _ _ ↦ safe_mul hp) ?_ h
  simpa [Safe] using hp.not_dvd_one

private lemma clear_prod (hp : p.Prime) (A : Finset ℚ) (f : ℚ → ℚ)
    (h : ∀ a ∈ A, Clear p (f a)) : Clear p (∏ a ∈ A, f a) := by
  refine Finset.prod_induction f (Clear p) (fun _ _ ↦ clear_mul hp) ?_ h
  simpa [Clear] using hp.not_dvd_one

private lemma clear_repeated {A : Finset ℚ} {W : ℚ[X]} (hp : p.Prime)
    (hw : W ∈ supported A) (hx : ∀ a ∈ A, Clear p (x-a)) : Clear p (W.eval x) := by
  unfold supported at hw
  induction hw using Submonoid.closure_induction with
  | mem P h =>
    obtain ⟨a, ha, rfl⟩ := h
    simpa only [eval_sub, eval_X, eval_C] using hx a ha
  | one =>
    rw [eval_one]
    simpa [Clear] using hp.not_dvd_one
  | mul P Q _ _ hP hQ =>
    rw [eval_mul]
    exact clear_mul hp hP hQ

variable {A B : Finset ℚ}

private lemma clear_pull (T : Cover A B) (hp : p.Prime)
    (ha : ∀ a ∈ A, Clear p (x-a)) (he : Clear p (T.E.eval x))
    (hb : ∀ b ∈ B, Safe p (T.P.eval x - b)) :
    ∀ b ∈ B, Clear p (T.P.eval x - b) := by
  have h : Clear p ((∏ b ∈ B, (T.P - C b)).eval x) := by
    rw [T.pull, eval_mul, eval_mul, eval_prod]
    apply clear_mul hp (clear_repeated hp T.repeated ha)
    apply clear_mul hp _ he
    exact clear_prod hp A _ fun a h ↦ by simpa only [eval_sub, eval_X, eval_C] using ha a h
  simp only [eval_prod, eval_sub, eval_C] at h
  intro b hmem
  rw [← Finset.mul_prod_erase B _ hmem] at h
  exact clear_left hp (hb b hmem) (safe_prod hp _ _ fun a ha' ↦
    hb a (Finset.mem_of_mem_erase ha')) h

private lemma extra_eval_ne (T : Cover A B) (hx : T.P.eval x ∉ B) : T.E.eval x ≠ 0 := by
  have h : (∏ b ∈ B, (T.P - C b)).eval x ≠ 0 := by
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_
    rw [eval_sub, eval_C]
    exact sub_ne_zero.mpr (fun he ↦ hx (he ▸ hb))
  rw [T.pull, eval_mul, eval_mul] at h
  exact right_ne_zero_of_mul (right_ne_zero_of_mul h)

private def denomSet (A : Finset ℚ) : Finset ℕ :=
  A.biUnion fun a ↦ a.den.primeFactors

private lemma outside_denoms (hp : p.Prime) (h : p ∉ denomSet A) :
    ∀ a ∈ A, Safe p a :=
  fun a ha hd ↦ h (Finset.mem_biUnion.mpr
    ⟨a, ha, Nat.mem_primeFactors.mpr ⟨hp, hd, a.den_ne_zero⟩⟩)

private lemma prime_subset (T : Cover A B) :
    ∃ bad : Finset ℕ, ∀ {ι : Type} [Fintype ι] (z : ι → ℚ),
      (∀ i, z i ∉ A) → (∀ i, T.P.eval (z i) ∉ B) →
      markedPrimes B (fun i ↦ T.P.eval (z i)) ⊆
        (markedPrimes A z ∪ bad) ∪ Finset.univ.biUnion
          (fun i ↦ (T.E.eval (z i)).num.natAbs.primeFactors) := by
  obtain ⟨d, hd, hdvd⟩ := eval_den_dvd T.P
  refine ⟨d.primeFactors ∪ (denomSet A ∪ denomSet B), ?_⟩
  intro ι _ z ha hb p h
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.mp h
  have hp : p.Prime := by
    rcases Finset.mem_union.mp h with hp | hp
    · exact Nat.prime_of_mem_primeFactors hp
    · obtain ⟨b, _, hp⟩ := Finset.mem_biUnion.mp hp
      exact Nat.prime_of_mem_primeFactors hp
  by_contra hout
  simp only [Finset.mem_union, not_or] at hout
  obtain ⟨⟨hgood, hd', hA, hB⟩, hE⟩ := hout
  have hx : Safe p (z i) := by
    intro hd0
    exact hgood (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union.mpr (.inl
      (Nat.mem_primeFactors.mpr ⟨hp, hd0, (z i).den_ne_zero⟩))⟩)
  have hP : Safe p (T.P.eval (z i)) := by
    intro hdiv
    rcases hp.dvd_mul.mp (hdiv.trans (hdvd (z i))) with hdiv | hdiv
    · exact hd' (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hd.ne'⟩)
    · exact hx (hp.dvd_of_dvd_pow hdiv)
  have he : Clear p (T.E.eval (z i)) := by
    intro hdiv
    have hs := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (extra_eval_ne T (hb i)))
    exact hE (Finset.mem_biUnion.mpr ⟨i, hi, Nat.mem_primeFactors.mpr ⟨hp, hdiv, hs⟩⟩)
  have hclear : ∀ a ∈ A, Clear p (z i - a) := by
    intro a hmem hd0
    have hne : z i ≠ a := fun e ↦ ha i (e ▸ hmem)
    have hm := (mark_iff hp hx (outside_denoms hp hA a hmem) hne).mpr hd0
    exact hgood (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_union.mpr
      (.inr (Finset.mem_biUnion.mpr ⟨a, hmem, hm⟩))⟩)
  rcases Finset.mem_union.mp h with h'|h'
  · exact hP (Nat.dvd_of_mem_primeFactors h')
  obtain ⟨b, hmem, hmark⟩ := Finset.mem_biUnion.mp h'
  have hne : T.P.eval (z i) ≠ b := fun e ↦ hb i (e ▸ hmem)
  have hm := (mark_iff hp hP (outside_denoms hp hB b hmem) hne).mp hmark
  exact clear_pull T hp hclear he (fun a h ↦ safe_sub hp hP
    (outside_denoms hp hB a h)) b hmem hm

private lemma mass_mono {s t : Finset ℕ} (h : s ⊆ t) : logMass s ≤ logMass t :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun p _ _ ↦ Real.log_natCast_nonneg p)

private lemma mass_union (s t : Finset ℕ) : logMass (s ∪ t) ≤ logMass s + logMass t := by
  have h : 0 ≤ logMass (s ∩ t) := Finset.sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p
  have he : logMass (s ∪ t) + logMass (s ∩ t) = logMass s + logMass t :=
    Finset.sum_union_inter
  exact (le_add_of_nonneg_right h).trans_eq he

private lemma mass_biUnion {ι : Type} (s : Finset ι) (f : ι → Finset ℕ) :
    logMass (s.biUnion f) ≤ ∑ i ∈ s, logMass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logMass]
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (mass_union _ _).trans (add_le_add le_rfl ih)

private lemma mass_num (x : ℚ) (hx : x ≠ 0) :
    logMass x.num.natAbs.primeFactors ≤ qHeight x := by
  let n := x.num.natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hle : (∏ p ∈ n.primeFactors, p) ≤ max n x.den :=
    (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)).trans (le_max_left _ _)
  have hh := Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le (α := ℝ) |>.mpr hle)
  rw [Nat.cast_prod, Real.log_prod (fun p hp ↦
    (Nat.cast_pos (α := ℝ) |>.mpr (Nat.prime_of_mem_primeFactors hp).pos).ne')] at hh
  exact hh

/-- The additional logarithmic radical costs at most the degree of the
remaining factor times the sum of the input heights, up to a constant. -/
theorem mass_pullback (T : Cover A B) (ι : Type) [Fintype ι] :
    ∃ C : ℝ, ∀ z : ι → ℚ, (∀ i, z i ∉ A) → (∀ i, T.P.eval (z i) ∉ B) →
      logMass (markedPrimes B (fun i ↦ T.P.eval (z i))) ≤
      logMass (markedPrimes A z) + T.E.natDegree * (∑ i, qHeight (z i)) + C := by
  obtain ⟨bad, hbad⟩ := prime_subset T
  obtain ⟨c, hc⟩ := eval_height_upper T.E
  refine ⟨logMass bad + (Fintype.card ι : ℝ) * c, fun z ha hb ↦ ?_⟩
  apply (mass_mono (hbad z ha hb)).trans
  apply (mass_union _ _).trans
  apply (add_le_add (mass_union _ _) (mass_biUnion _ _)).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : ι) _ ↦
    (mass_num _ (extra_eval_ne T (hb i))).trans (hc (z i)))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  exact (add_le_add le_rfl hs).trans_eq (by ring)

end Erdos451.Marks
