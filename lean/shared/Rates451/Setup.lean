module

public import Rates451.Constants
public import Rates451.Window

@[expose] public section

/-!
# Parameters for the prime avoidance problem

The narrowest portion is cleared by taking a multiple. On the rest
the minimum relative width is at least the reciprocal of M squared.
-/

noncomputable section
namespace Erdos451.Rates

open Finset Real Fourier

def scale (M : ℕ) := 4*M^2

def primes (k M : ℕ) : Finset ℕ :=
  (primeWindow k).filter fun p => (1/(M:ℝ))^2 * p ≤ (p:ℝ) - k

def smallPart (k M : ℕ) := ∏ p ∈ primeWindow k \ primes k M, p

def multiplier (k M : ℕ) := k^2 * smallPart k M

def exponent (k M : ℕ) : ℝ :=
  log (modulus (primes k M) : ℝ)

def budget (k M : ℕ) : ℝ :=
  (k:ℝ) / (8192*(M:ℝ)^6 * log (2*(k:ℝ)))

def labelBound (M : ℕ) := 2 * cutoff (scale M) M

/-- Both conditions on k here are elementary and polynomial in M up to a logarithm. -/
structure Large (k M : ℕ) : Prop where
  pos : 1 ≤ M
  size : 32*M^2 ≤ k
  count : 4 ≤ budget k M

variable {M k p : ℕ}

lemma label_formula (M : ℕ) : labelBound M = 1048576*M^9 := by
  unfold labelBound cutoff scale
  ring

lemma saving_formula (M : ℕ) : saving (scale M) M = 1/(8192*(M:ℝ)^5) := by
  unfold saving scale
  push_cast
  ring

lemma subset (k M : ℕ) : primes k M ⊆ primeWindow k := filter_subset _ _

lemma Large.lower (h : Large k M) : 32 ≤ k :=
  le_trans (by
    have hu : 0 < M^2 := pow_pos h.pos 2
    omega) h.size

lemma Large.multiple (h : Large k M) : 2*k < multiplier k M := by
  have hl := h.lower
  have hp : 0 < smallPart k M :=
    prod_pos fun _ hi => (mem_primeWindow.mp (mem_sdiff.mp hi).1).2.2.pos
  exact lt_of_lt_of_le (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    (Nat.le_mul_of_pos_right _ hp)

lemma Large.frame (h : Large k M) :
    Frame (scale M) k (primes k M) (fun _ => multiplier k M) := by
  have hk := h.lower
  have hm := h.pos
  have hA : 1 ≤ scale M := by unfold scale; exact Nat.mul_pos (by decide) (pow_pos hm 2)
  refine ⟨by omega,hA,?_,?_,fun _ hp => multiplier_unit (by omega) (subset k M) hp⟩
  · intro p hp
    obtain ⟨lo,hi,pp⟩ := mem_primeWindow.mp (subset k M hp)
    exact ⟨pp,lo,hi⟩
  · intro p hp
    obtain ⟨hw,hd⟩ := mem_filter.mp hp
    have lo := (mem_primeWindow.mp hw).1
    have hs := h.size
    refine ⟨hA,by unfold scale; omega,?_⟩
    have he : 4 ≤ (scale M:ℝ)*(1/(M:ℝ))^2 := by
      unfold scale
      push_cast
      field_simp
      norm_num
    have hu : 4*(p:ℝ) ≤ (scale M:ℝ)*((p-k:ℕ):ℝ) := by
      rw [Nat.cast_sub lo.le]
      linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) p),
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (scale M))]
    exact_mod_cast hu

lemma upper_part (h : 1 ≤ M) :
    (smallPart k M:ℝ) ≤ exp (4*(1/(M:ℝ))*k) :=
  near_product (by positivity) (fun _ hw hd => mem_filter.mpr ⟨hw, hd⟩)

lemma card_le (k M : ℕ) : (primes k M).card ≤ 2*k := by
  have hs : primes k M ⊆ range (2*k) :=
    fun _ hp => mem_range.mpr (mem_primeWindow.mp (subset k M hp)).2.1
  exact (card_le_card hs).trans (by simp)

lemma exponent_pos (k M : ℕ) : 0 < (modulus (primes k M):ℝ) := by
  exact_mod_cast (prod_pos (s:=primes k M) (f:=id)
    (fun _ h => (mem_primeWindow.mp (subset k M h)).2.2.pos) :
    (0:ℕ) < ∏ p ∈ primes k M, p)

lemma exponent_le (k M : ℕ) : exponent k M ≤ 4*(k:ℝ) :=
  (log_le_iff_le_exp (exponent_pos k M)).mpr (far_product (subset k M))

end Erdos451.Rates
