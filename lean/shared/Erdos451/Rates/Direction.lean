module

public import Erdos451.Rates.Choose
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Associated

/-!
# Assigning one direction to each prime

The profile with all labels zero may be sent to any direction.
A prime belongs to just one factor, even if its profile is zero.
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Arithmetic
open Finset

variable {β : Type} {r m : ℕ}

def form (a : Fin r → ℤ) (j : Fin r) (x : Fin r → ℤ) (i : Fin r) : ℤ :=
  a j * x i - a i * x j

/-- The pairwise condition used before taking the quotients. -/
def Separated (m : ℕ) (x : Fin r → ℤ) : Prop :=
  ∀ i j, i ≠ j → ∀ a b : ℤ, a.natAbs ≤ m → b.natAbs ≤ m →
    (a ≠ 0 ∨ b ≠ 0) → a * x i - b * x j ≠ 0

theorem form_ne {a x : Fin r → ℤ} {i j : Fin r} (hx : Separated m x)
    (ha : ∀ k, (a k).natAbs ≤ m) (hj : a j ≠ 0) (hij : i ≠ j) :
    form a j x i ≠ 0 := hx i j hij _ _ (ha _) (ha _) (.inl hj)

theorem form_mod {a x y : Fin r → ℤ} (j i : Fin r) {l : ℤ}
    (h : ∀ k, x k ≡ y k [ZMOD l]) :
    form a j x i ≡ form a j y i [ZMOD l] :=
  ((h i).mul_left _).sub ((h j).mul_left _)

theorem form_dvd {a x : Fin r → ℤ} (j i : Fin r) {l : ℤ} (h : ∀ k, l ∣ x k) :
    l ∣ form a j x i :=
  dvd_sub (dvd_mul_of_dvd_right (h _) _) (dvd_mul_of_dvd_right (h _) _)

private theorem assign_one [Nonempty β] {a : β → Fin r → ℤ} (j : β → Fin r)
    (hall : ∀ h : Fin r → ℤ, h ≠ 0 → (∀ i, (h i).natAbs ≤ m) → ∃ b, a b = h)
    {x : Fin r → ℤ} {c p : ℕ}
    (hz : ∀ i, ∃ h : ℤ, h.natAbs ≤ m ∧ x i ≡ (c : ℤ) * h [ZMOD (p : ℤ)]) :
    ∃ b, ∀ i, (p : ℤ) ∣ form (a b) (j b) x i := by
  choose h hle he using hz
  by_cases h0 : h = 0
  · obtain ⟨b⟩ := ‹Nonempty β›
    refine ⟨b, fun i => form_dvd _ _ ?_⟩
    intro k
    exact Int.modEq_zero_iff_dvd.mp (by simpa [h0] using he k)
  obtain ⟨b, hb⟩ := hall h h0 hle
  refine ⟨b, fun i => Int.modEq_zero_iff_dvd.mp ?_⟩
  have hh := form_mod (a := a b) (j b) i he
  rwa [show form (a b) (j b) (fun k => (c : ℤ) * h k) i = 0 by
    unfold form
    rw [hb]
    ring] at hh

lemma prime_mem {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {p : ℕ} (hp : p.Prime) (h : p ∣ ∏ i ∈ s, i) : p ∈ s := by
  obtain ⟨i, hi, hd⟩ := (Nat.prime_iff.mp hp).exists_mem_finset_dvd h
  exact (Nat.prime_dvd_prime_iff_eq hp (hs i hi)).mp hd ▸ hi

lemma prime_product_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {v : ℤ} (h : ∀ p ∈ s, (p : ℤ) ∣ v) : ((∏ i ∈ s, i : ℕ) : ℤ) ∣ v := by
  have h' (p) (hp : p ∈ s) : p ∣ v.natAbs := by
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    exact h _ hp
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  clear h
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    have hp' := hs p (mem_insert_self _ _)
    have hs' (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hc := hp'.coprime_iff_not_dvd.mpr (fun hd => hp (prime_mem hs' hp' hd))
    exact hc.mul_dvd_of_dvd_of_dvd (h' _ (mem_insert_self _ _))
      (ih hs' (fun _ hq => h' _ (mem_insert_of_mem hq)))

structure Assignment (s : Finset ℕ) (a : β → Fin r → ℤ)
    (j : β → Fin r) (x : Fin r → ℤ) where
  block : β → Finset ℕ
  prime (b) : ∀ p ∈ block b, Nat.Prime p
  disjoint {b c} : b ≠ c → ∀ p ∈ block b, p ∉ block c
  total [Fintype β] : (∏ b, ∏ p ∈ block b, p) = ∏ p ∈ s, p
  divides (b i) : ((∏ p ∈ block b, p : ℕ) : ℤ) ∣ form (a b) (j b) x i

variable {s : Finset ℕ} {a : β → Fin r → ℤ} {j : β → Fin r} {x : Fin r → ℤ}

theorem assign [Nonempty β] [DecidableEq β]
    (hall : ∀ h : Fin r → ℤ, h ≠ 0 → (∀ i, (h i).natAbs ≤ m) → ∃ b, a b = h)
    (hs : ∀ p ∈ s, Nat.Prime p) {c : ℕ → ℕ}
    (hz : ∀ i, ∀ p ∈ s, ∃ h : ℤ, h.natAbs ≤ m ∧ x i ≡ (c p : ℤ) * h [ZMOD (p : ℤ)]) :
    Nonempty (Assignment s a j x) := by
  choose! t ht using fun p hp => assign_one j hall (fun i => hz i p hp)
  refine ⟨⟨fun b => s.filter (fun p => t p = b),
    fun _ p hp => hs p (mem_filter.mp hp).1, ?_, ?_, ?_⟩⟩
  · intro b c h p hb hc
    exact h ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hc).2)
  · intro
    exact prod_fiberwise s t (fun p => p)
  · intro b i
    refine prime_product_dvd (fun p hp => hs p (mem_filter.mp hp).1) ?_
    intro p hp
    obtain ⟨hp, hpb⟩ := mem_filter.mp hp
    exact hpb ▸ ht _ hp i

namespace Assignment

variable (w : Assignment s a j x)

def core (b : β) : ℕ := ∏ p ∈ w.block b, p

lemma positive (b) : 0 < w.core b :=
  prod_pos (fun p hp => (w.prime _ p hp).pos)

lemma coprime {b c} (h : b ≠ c) : (w.core b).Coprime (w.core c) := by
  apply Nat.coprime_of_dvd
  intro p hp hb hc
  exact w.disjoint h p (prime_mem (w.prime b) hp hb) (prime_mem (w.prime c) hp hc)

def quotient (b : β) (i : Fin r) : ℤ := form (a b) (j b) x i / (w.core b : ℤ)

lemma exact_division (b : β) (i : Fin r) :
    w.quotient b i * (w.core b : ℤ) = form (a b) (j b) x i :=
  Int.ediv_mul_cancel (w.divides b i)

lemma core_le (hr : 2 ≤ r) (hx : Separated m x)
    (ha : ∀ b k, (a b k).natAbs ≤ m) (hj : ∀ b, a b (j b) ≠ 0) (b : β) :
    ∃ i, w.core b ≤ (form (a b) (j b) x i).natAbs := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  obtain ⟨i, hi⟩ := exists_ne (j b)
  refine ⟨i,Nat.le_of_dvd (Int.natAbs_pos.mpr (form_ne hx (ha b) (hj b) hi)) ?_⟩
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  exact w.divides _ _

end Assignment
end Erdos451.Rates.Arithmetic
