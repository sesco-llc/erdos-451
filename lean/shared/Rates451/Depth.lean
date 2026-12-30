module

public import Rates451.Setup
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The total cost of the short prime intervals

A direct application of the binomial estimate to each logarithmic
range gives the bound without a theorem on primes in short intervals.
-/

noncomputable section
namespace Erdos451.Rates.Weighted
open Finset Real Fourier
variable {k p A : ℕ} {s : Finset ℕ} {a : ℕ → ℕ}

def depth (k p : ℕ) : ℝ := log ((p:ℝ)/(p-k:ℝ))

lemma depth_pos (hp : k < p) : 0 ≤ depth k p := by
  have hk : (k:ℝ) < p := by exact_mod_cast hp
  exact log_nonneg ((one_le_div (by linarith)).mpr (by linarith))

lemma level (hs : s ⊆ primeWindow k) (j : ℕ) :
    (∑ p ∈ s, if (j:ℝ) < depth k p then log (p:ℝ) else 0) ≤
      4 * exp (-(j:ℝ)/2) * k := by
  let t := s.filter fun p => (j:ℝ) < depth k p
  have ht : t ⊆ primeWindow k := (filter_subset _ _).trans hs
  have h := prime_slice (exp_pos (-(j:ℝ)/2)) ht (by
    intro p hp
    have hj := (mem_filter.mp hp).2
    have hl : (k:ℝ) < p := by exact_mod_cast (mem_primeWindow.mp (ht hp)).1
    have hu : (p:ℝ) ≤ 2*k := by exact_mod_cast (mem_primeWindow.mp (ht hp)).2.1.le
    have hpos : (0:ℝ) < p := (Nat.cast_nonneg _).trans_lt hl
    have hh := (lt_log_iff_exp_lt (by positivity : 0 < (p:ℝ)/(p-k:ℝ))).mp hj
    rw [lt_div_iff₀ (by linarith)] at hh
    rw [← exp_nat_mul,Nat.cast_ofNat,show 2 * (-(j:ℝ)/2) = -j by ring,exp_neg]
    field_simp
    linarith)
  rw [← sum_filter]
  have hpos (p : ℕ) (hp : p ∈ t) : 0 < (p:ℝ) := by
    exact_mod_cast (mem_primeWindow.mp (ht hp)).2.2.pos
  rw [Nat.cast_prod] at h
  have hu := (log_le_iff_le_exp (prod_pos hpos)).mpr h
  rw [Real.log_prod (fun p hp => (hpos p hp).ne')] at hu
  exact hu

lemma levels_cost (N k : ℕ) :
    (∑ i ∈ range N, 4 * exp (-(i:ℝ)/2) * k) ≤ 12*(k:ℝ) := by
  let f (i : ℕ) := 12*exp (-(i:ℝ)/2)*k
  calc
    _ ≤ ∑ i ∈ range N, (f i - f (i+1)) := by
      apply sum_le_sum
      intro i _
      dsimp [f]
      rw [Nat.cast_add, Nat.cast_one,
        show -((i:ℝ)+1)/2 = -(i:ℝ)/2 + -(1/2) by ring, exp_add, exp_neg (1/2)]
      have he : (exp (1/2))⁻¹ ≤ 2/3 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        linarith [add_one_le_exp ((1:ℝ)/2)]
      rw [← sub_mul]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg (α:=ℝ) k)
      linarith only [mul_le_mul_of_nonneg_left he (exp_pos (-(i:ℝ)/2)).le]
    _ ≤ _ := by
      rw [sum_range_sub']
      apply (sub_le_self _ (by dsimp [f]; positivity)).trans
      simp [f]

lemma count_levels (x : ℝ) (N : ℕ) (h : x ≤ N) (y : ℝ) (hy : 0 ≤ y) :
    x*y ≤ ∑ j ∈ range N, if (j:ℝ) < x then y else 0 := by
  have hu := Nat.ceil_le.mpr h
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hy
  apply (Nat.le_ceil x).trans
  apply Nat.cast_le.mpr
  apply le_trans (Finset.card_range ⌈x⌉₊).ge
  exact card_le_card fun j hj => mem_filter.mpr
    ⟨mem_range.mpr ((mem_range.mp hj).trans_le hu),Nat.lt_ceil.mp (mem_range.mp hj)⟩

lemma depth_total (hs : s ⊆ primeWindow k) :
    (∑ p ∈ s, depth k p * log (p:ℝ)) ≤ 12 * k := by
  let N := s.sup fun p => ⌈depth k p⌉₊
  calc
    _ ≤ ∑ p ∈ s, ∑ j ∈ range N, if (j:ℝ) < depth k p then log (p:ℝ) else 0 := by
      apply sum_le_sum
      intro p hp
      exact count_levels _ _ ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr (le_sup (f:=fun p => ⌈depth k p⌉₊) hp))) _ (log_natCast_nonneg _)
    _ ≤ _ := by
      rw [sum_comm]
      exact (sum_le_sum (fun j _ => level hs j)).trans (levels_cost N k)

/-- Count the first sixteen levels directly, then use the prime estimate. -/
lemma first_levels {K : ℕ} {u : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hl : ∀ p ∈ s, L ≤ log (p:ℝ))
    (hm : (K:ℝ) ≤ 16 * s.card * L)
    (ht : ∀ j : ℕ, (∑ p ∈ s, if (j:ℝ) < u p then log (p:ℝ) else 0) ≤
      20 * exp (-(j:ℝ)/2) * K) :
    (∑ p ∈ s, u p) ≤ 17 * s.card := by
  have h8 : exp (-8) ≤ 1 / 1024 := by
    rw [exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h : (5/2:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
    apply le_trans (b := (5/2:ℝ)^8) (by norm_num)
    convert pow_le_pow_left₀ (by norm_num) h 8 using 1
    rw [← exp_nat_mul]
    norm_num
  let N := s.sup fun p => ⌈u p - 16⌉₊
  have htail : (∑ p ∈ s, (u p-16)*L) ≤ exp (-8) * (5 * (12 * K)) := by
    calc
      _ ≤ ∑ p ∈ s, ∑ j ∈ range N,
          if (↑(j+16:ℕ):ℝ) < u p then log (p:ℝ) else 0 := by
        apply sum_le_sum
        intro p hp
        have hc : u p-16 ≤ N := (Nat.le_ceil _).trans
          (Nat.cast_le.mpr (le_sup (f:=fun p => ⌈u p - 16⌉₊) hp))
        refine (count_levels _ _ hc L hL.le).trans ?_
        apply sum_le_sum
        intro j _
        simp only [lt_sub_iff_add_lt, Nat.cast_add, Nat.cast_ofNat]
        split
        · exact hl p hp
        · exact le_rfl
      _ ≤ ∑ j ∈ range N, 20 * exp (-(↑(j+16:ℕ):ℝ)/2) * K := by
        rw [sum_comm]
        exact sum_le_sum fun j _ => ht _
      _ = exp (-8) * (5 * (∑ j ∈ range N, 4 * exp (-(j:ℝ)/2) * K)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        rw [Nat.cast_add, Nat.cast_ofNat, show -((j:ℝ)+16)/2 = -8 + -(j:ℝ)/2 by ring,
          exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (levels_cost N K)
        (by norm_num)) (exp_pos _).le
  apply le_of_mul_le_mul_right _ hL
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_const, nsmul_eq_mul] at htail
  linarith only [htail,hm,Nat.cast_nonneg (α:=ℝ) K,
    mul_le_mul_of_nonneg_right h8 (show 0 ≤ 5 * (12 * (K:ℝ)) by positivity)]

end Erdos451.Rates.Weighted
