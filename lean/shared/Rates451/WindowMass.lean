/-
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in verification/upstream/LICENSE-mathlib.
Authors: Patrick Stevens, Bolton Bailey
The estimate for the small factors is adapted from Mathlib.NumberTheory.Bertrand.
Here we keep the contribution from the entire open prime interval.
-/
module

public import Rates451.Growth
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Primorial

@[expose] public section

noncomputable section
namespace Erdos451.Rates
open Nat Finset Fourier

lemma binomial_window (n : ℕ) (n_large : 2 < n) :
    centralBinom n =
      (∏ p ∈ range (2*n/3+1), p ^ (centralBinom n).factorization p) *
      (∏ p ∈ primeWindow n, p ^ (centralBinom n).factorization p) := by
  have hd : Disjoint (range (2*n/3+1)) (primeWindow n) := by
    apply Finset.disjoint_left.mpr
    intro p ha hb
    have := mem_range.mp ha
    have := (mem_primeWindow.mp hb).1
    omega
  rw [← Finset.prod_union hd]
  refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
  apply Finset.prod_subset
  · intro x hx
    rw [mem_range]
    rcases mem_union.mp hx with h|h
    · have := mem_range.mp h; omega
    · have := (mem_primeWindow.mp h).2.1; omega
  intro x hx h2x
  have huu := mem_range.mp hx
  rw [mem_union,mem_range,mem_primeWindow] at h2x
  by_cases h : x.Prime
  · have he : x ≠ 2*n := by
      rintro rfl
      exact (Nat.not_prime_mul (by decide : (2:ℕ) ≠ 1) (by omega : n ≠ 1)) h
    have hn : x ≤ n := by
      by_contra! ht
      exact h2x (Or.inr ⟨ht,by omega,h⟩)
    rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large
      hn (by omega), Nat.pow_zero]
  · rw [factorization_eq_zero_of_not_prime n.centralBinom h,Nat.pow_zero]

lemma binomial_upper (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2*n)^sqrt (2*n) * 4^(2*n/3) * modulus (primeWindow n) := by
  rw [binomial_window n n_large]
  apply mul_le_mul'
  swap
  · apply Finset.prod_le_prod
    intro p hp
    obtain ⟨h₁,_,h₂⟩ := mem_primeWindow.mp hp
    refine (pow_right_mono₀ h₂.one_lt.le ?_).trans (pow_one p).le
    exact Nat.factorization_choose_le_one (by nlinarith)
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [← this, ←
    Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_const]
    refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
    refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
    exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le


end Erdos451.Rates
