module

public import Erdos451.Rates.Weights
public import Erdos451.Rates.WideArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic cost of the direction assigned to each prime
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates

open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective
open Filter MvPolynomial
open JetCount
open Fintype (card)
open Real

open Finset

variable {r : ℕ} {β : Type} [Fintype β] {a : β → Fin r → ℤ}

def Light (a : β → Fin r → ℤ) (G : β → ℕ) : Prop :=
  ∑ b, loss (a b) * log (G b) ≤
    (10^4 * (r:ℝ)) * ∑ b, log (G b)

namespace Arithmetic

omit [Fintype β] in
private lemma weak_assign {B c p : ℕ} {x h : Fin r → ℤ} (j : β → Fin r) (hB : 1 ≤ B)
    (hr : 2 ≤ r)
    (hall : ∀ h : Fin r → ℤ, h ≠ 0 → (∀ i, (h i).natAbs ≤ B) → ∃ b, a b = h)
    (hz : ∀ i, (h i).natAbs ≤ B ∧ x i ≡ (c : ℤ) * h i [ZMOD (p : ℤ)]) :
    ∃ b, (∀ i, (p:ℤ) ∣ form (a b) (j b) x i) ∧
      expense (a b) ≤ (r:ℝ) + expense h := by
  by_cases h0 : h = 0
  · obtain ⟨b,hb⟩ := hall (fun _ => 1) (by
      intro hn
      have := congrFun hn ⟨0,by omega⟩
      simp at this) (fun _ => hB)
    refine ⟨b,fun i => form_dvd _ _ ?_,?_⟩
    · intro i
      exact Int.modEq_zero_iff_dvd.mp (by simpa [h0] using (hz i).2)
    · apply le_add_of_le_of_nonneg _ (expense_nonneg h)
      rw [hb]
      have hl : log (1+(1:ℤ).natAbs) ≤ 1 := by
        have hv := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
        norm_num at hv ⊢
        exact hv
      unfold expense
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_of_le_one_right (by positivity) hl
  obtain ⟨b,hb⟩ := hall h h0 (fun i => (hz i).1)
  refine ⟨b,fun i => Int.modEq_zero_iff_dvd.mp ?_,?_⟩
  · have hh := form_mod (a:=a b) (j b) i (fun i => (hz i).2)
    rwa [show form (a b) (j b) (fun k => (c:ℤ) * h k) i = 0 by
      unfold form
      rw [hb]
      ring] at hh
  · rw [hb]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

private lemma whole_log {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    log ((∏ p ∈ s, p : ℕ) : ℝ) = ∑ p ∈ s, log (p:ℝ) := by
  rw [Nat.cast_prod]
  exact log_prod (fun p hp => Nat.cast_ne_zero.mpr (hs p hp).ne_zero)

omit [Fintype β] in
private lemma sum_charge {s : Finset ℕ}
    (h : Fin r → ℕ → ℤ) (t : ℕ → β)
    (ht : ∀ p ∈ s, expense (a (t p)) ≤ (r:ℝ) + expense (fun i => h i p))
    (hs : ∀ p ∈ s, Nat.Prime p)
    (hz : ∀ i, ∑ p ∈ s, log (1+((h i p).natAbs:ℝ)) * log (p:ℝ) ≤
        360 * log ((∏ p ∈ s, p : ℕ) : ℝ)) :
    ∑ p ∈ s, loss (a (t p)) * log (p:ℝ) ≤
      (10^4 * (r:ℝ)) * ∑ p ∈ s, log (p:ℝ) := by
  let D := ∑ p ∈ s, log (p:ℝ)
  have hd : 0 ≤ D := sum_nonneg fun i _ => log_natCast_nonneg _
  have he : ∑ p ∈ s, expense (fun i => h i p) * log (p:ℝ) ≤ r * (360 * D) := by
    simp only [expense, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h₁ := Finset.sum_le_sum (s:=univ) (fun i _ => hz i)
    rwa [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,whole_log hs] at h₁
  have hd' : 0 ≤ (r:ℝ) * D := mul_nonneg (Nat.cast_nonneg _) hd
  calc
    _ ≤ ∑ p ∈ s, (552*(r:ℝ) + 24 * expense (fun i => h i p)) * log (p:ℝ) := by
      refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)
      unfold loss
      linarith only [ht p hp]
    _ = 552*(r:ℝ)*D + 24 * (∑ p ∈ s, expense (fun i => h i p) * log (p:ℝ)) := by
      unfold D
      simp only [mul_assoc, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (10^4 * (r:ℝ)) * D := by linarith only [he, hd']

theorem light_assignment [Nonempty β] [DecidableEq β] {B : ℕ} {s : Finset ℕ}
    {x : Fin r → ℤ} {j : β → Fin r} {c : ℕ → ℕ} (hr : 2 ≤ r) (hB : 1 ≤ B)
    (hall : ∀ h : Fin r → ℤ, h ≠ 0 → (∀ i, (h i).natAbs ≤ B) → ∃ b, a b = h)
    (hs : ∀ p ∈ s, Nat.Prime p)
    (hz : ∀ i, ∃ h : ℕ → ℤ,
        (∀ p ∈ s, (h p).natAbs ≤ B ∧ x i ≡ (c p : ℤ) * h p [ZMOD (p : ℤ)]) ∧
        ∑ p ∈ s, log (1 + ((h p).natAbs : ℝ)) * log (p : ℝ) ≤
          360 * log ((∏ p ∈ s, p : ℕ) : ℝ)) :
    ∃ w : Assignment s a j x, Light a w.core := by
  choose h hmod hsum using hz
  choose! t ht he using fun p hp =>
    weak_assign (h:=fun i => h i p) j hB hr hall (fun i => hmod i p hp)
  let w : Assignment s a j x := {
    block := fun b => s.filter (fun p => t p = b)
    prime := fun _ p hp => hs p (mem_filter.mp hp).1
    disjoint := fun h p hb hc => h ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hc).2)
    total := fun {_} => prod_fiberwise s t (fun p => p)
    divides := by
      intro b i
      refine prime_product_dvd (fun p hp => hs p (mem_filter.mp hp).1) ?_
      intro p hp
      obtain ⟨hp, hpb⟩ := mem_filter.mp hp
      exact hpb ▸ ht _ hp i }
  refine ⟨w, ?_⟩
  have e (b : β) : log (w.core b : ℝ) = ∑ p ∈ s with t p = b, log (p:ℝ) :=
    whole_log (w.prime b)
  unfold Light
  simp only [e, Finset.mul_sum]
  have eq : ∑ b, ∑ p ∈ s with t p = b, loss (a b) * log (p:ℝ) =
      ∑ p ∈ s, loss (a (t p)) * log (p:ℝ) := by
    apply Eq.trans _ (Finset.sum_fiberwise s t (fun p => loss (a (t p)) * log (p:ℝ)))
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [eq, Finset.sum_fiberwise, ← Finset.mul_sum]
  exact sum_charge h t he hs hsum

end Arithmetic

end Erdos451.Rates
