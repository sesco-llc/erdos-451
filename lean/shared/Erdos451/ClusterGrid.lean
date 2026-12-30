module

public import Erdos451.Interface
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Avoiding the exceptional polynomial on an integer grid

A common denominator is chosen to be nonzero on every nonzero label
profile. Clearing that denominator leaves a nonzero polynomial on the
full grid because setting the denominator to one gives a right inverse.
-/

noncomputable section

open MvPolynomial

namespace Erdos451.Cluster

variable {ι : Type} [Fintype ι]

theorem chooseGridPoint {G : MvPolynomial ι ℚ} (hg : G ≠ 0) (S : Finset ℤ)
    (hs : G.totalDegree < S.card) :
    ∃ x : ι → ℤ, (∀ i, x i ∈ S) ∧ eval (fun i => (x i : ℚ)) G ≠ 0 := by
  classical
  let T := S.image (fun n : ℤ => (n : ℚ))
  have hc : T.card = S.card := Finset.card_image_of_injective S Int.cast_injective
  by_contra! h
  apply hg
  refine G.eq_zero_of_eval_zero_at_prod_finset (fun _ => T) (fun i => ?_) ?_
  · exact (G.degreeOf_le_totalDegree i).trans_lt (hc.symm ▸ hs)
  intro y hy
  choose x hx hx' using fun i => Finset.mem_image.mp (hy i)
  rw [← show (fun i => (x i : ℚ)) = y from funext hx']
  exact h x hx

theorem chooseIntegerPoint {G : MvPolynomial ι ℚ} (hg : G ≠ 0) :
    ∃ x : ι → ℤ, eval (fun i => (x i : ℚ)) G ≠ 0 := by
  let S := (Finset.range (G.totalDegree + 1)).image (fun i : ℕ => (i : ℤ))
  have hs : G.totalDegree < S.card := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨x, _, hx⟩ := chooseGridPoint hg S hs
  exact ⟨x, hx⟩

def chart (w : ι → ℤ) (x : Option ι → ℤ) : ℤ :=
  x none + ∑ i, w i * x (some i)

def labels [DecidableEq ι] (B : ℕ) : Finset (Option ι → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(B : ℤ)) (B : ℤ))

theorem mem_labels [DecidableEq ι] {B : ℕ} {h : Option ι → ℤ} :
    h ∈ labels B ↔ ∀ i, (h i).natAbs ≤ B := by
  rw [labels, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]
  exact forall_congr' fun _ => by omega

private def digitForm (h : Option ι → ℤ) : MvPolynomial ι ℚ :=
  C (h none : ℚ) + ∑ i, X i * C (h (some i) : ℚ)

private theorem eval_digitForm (h : Option ι → ℤ) (w : ι → ℤ) :
    eval (fun i => (w i : ℚ)) (digitForm h) = (chart w h : ℚ) := by
  simp [digitForm, chart]

private theorem digitForm_ne_zero {h : Option ι → ℤ} (hh : h ≠ 0) : digitForm h ≠ 0 := by
  classical
  intro he
  have hw (w : ι → ℤ) : chart w h = 0 := by
    have h' := eval_digitForm h w
    rw [he, map_zero] at h'
    exact_mod_cast h'.symm
  have hn : h none = 0 := by simpa [chart] using hw 0
  apply hh
  funext i
  cases i with
  | none => exact hn
  | some i =>
    simpa [chart, hn, ite_mul] using hw (fun j => if j = i then 1 else 0)

theorem chooseChart (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ∃ w : ι → ℤ, ∀ h : Option ι → ℤ, h ∈ labels B → chart w h = 0 → h = 0 := by
  classical
  let T : Finset (Option ι → ℤ) := (labels B).erase 0
  have hprod : (∏ h ∈ T, digitForm h) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hh => digitForm_ne_zero (Finset.mem_erase.mp hh).1
  obtain ⟨w, hw⟩ := chooseIntegerPoint hprod
  rw [map_prod] at hw
  refine ⟨w, fun h hh hc => ?_⟩
  by_contra h0
  have he := Finset.prod_ne_zero_iff.mp hw h (Finset.mem_erase.mpr ⟨h0, hh⟩)
  rw [eval_digitForm, hc, Int.cast_zero] at he
  exact he rfl

private def denominator (w : ι → ℤ) : MvPolynomial (Option ι) ℚ :=
  X none + ∑ i, C (w i : ℚ) * X (some i)

private def value (w : ι → ℤ) (x : Option ι → ℚ) : ℚ :=
  x none + ∑ i, (w i : ℚ) * x (some i)

private theorem eval_denominator (w : ι → ℤ) (x : Option ι → ℚ) :
    eval x (denominator w) = value w x := by
  simp [denominator, value]

private theorem clearChart (w : ι → ℤ) (F : MvPolynomial ι ℚ) :
    ∃ (n : ℕ) (G : MvPolynomial (Option ι) ℚ), ∀ x : Option ι → ℚ, value w x ≠ 0 →
      eval x G = value w x ^ n * eval (fun i => x (some i) / value w x) F := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨a, P, hP⟩ := hp
    obtain ⟨b, Q, hQ⟩ := hq
    refine ⟨a+b, P * denominator w ^ b + Q * denominator w ^ a, fun x hx => ?_⟩
    simp only [map_add, map_mul, map_pow, eval_denominator, hP x hx, hQ x hx, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a, P, hP⟩ := hp
    refine ⟨a+1, P * X (some i), fun x hx => ?_⟩
    simp only [map_mul, hP x hx, eval_X, pow_succ, div_eq_mul_inv]
    rw [show value w x ^ a * value w x *
          (eval (fun i => x (some i) * (value w x)⁻¹) p * (x (some i) * (value w x)⁻¹)) =
        value w x ^ a * eval (fun i => x (some i) * (value w x)⁻¹) p * x (some i) *
          (value w x * (value w x)⁻¹) by ring, mul_inv_cancel₀ hx, mul_one]

def point (w : ι → ℤ) (x : Option ι → ℤ) (i : ι) : ℚ :=
  (x (some i) : ℚ) / (chart w x : ℚ)

theorem chooseChartPoint (w : ι → ℤ) (A : Finset ℚ) {F : MvPolynomial ι ℚ} (hf : F ≠ 0) :
    ∃ C : ℕ, ∀ S : Finset ℤ, C < S.card →
      ∃ x : Option ι → ℤ, (∀ i, x i ∈ S) ∧ chart w x ≠ 0 ∧
        eval (point w x) F ≠ 0 ∧ (∀ i, point w x i ∉ A) := by
  classical
  let F' := F * ∏ i : ι, ∏ a ∈ A, (X i - MvPolynomial.C a)
  have hf' : F' ≠ 0 := by
    refine mul_ne_zero hf (Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    intro he
    have hu := congrArg (eval (fun _ => a + 1)) he
    simp at hu
  obtain ⟨n, G, hg⟩ := clearChart w F'
  have hne : denominator w * G ≠ 0 := by
    obtain ⟨y, hy⟩ := chooseIntegerPoint hf'
    let b : Option ι → ℚ := fun i => match i with
      | none => 1 - ∑ j, (w j : ℚ) * (y j : ℚ)
      | some j => (y j : ℚ)
    have hb : value w b = 1 := by simp [value, b]
    intro he
    have hu := congrArg (eval b) he
    rw [map_mul, eval_denominator, hg b (by rw [hb]; exact one_ne_zero), hb] at hu
    simp [b, hy] at hu

  refine ⟨(denominator w * G).totalDegree, fun S hs => ?_⟩
  obtain ⟨x, hx, he⟩ := chooseGridPoint hne S hs
  rw [map_mul, eval_denominator] at he
  have hv := left_ne_zero_of_mul he
  have hu := right_ne_zero_of_mul he
  rw [hg _ hv] at hu
  have hd : value w (fun i => (x i : ℚ)) = (chart w x : ℚ) := by
    simp [value, chart]
  rw [hd] at hv hu
  have hm : eval (point w x) F' ≠ 0 := right_ne_zero_of_mul hu
  refine ⟨x, hx, Int.cast_ne_zero.mp hv, ?_, ?_⟩
  · simp only [F', map_mul] at hm
    exact left_ne_zero_of_mul hm
  · intro i hi
    simp only [F', map_mul, map_prod] at hm
    have h₁ := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hm) i (Finset.mem_univ _)
    have h₂ := Finset.prod_ne_zero_iff.mp h₁ (point w x i) hi
    simp at h₂

end Erdos451.Cluster

