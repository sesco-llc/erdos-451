module

public import Rates451.Depth
public import Rates451.MassReal

@[expose] public section

/-!
# A local Fourier test for each prime
-/

noncomputable section
namespace Erdos451.Rates.Weighted
open Finset Real Fourier
variable {k p A M : ℕ} {s : Finset ℕ} {a : ℕ → ℕ}

def shape (k p : ℕ) := ⌈4*(p:ℝ)/(p-k:ℝ)⌉₊

lemma shape_pos (hp : k < p) : 1 ≤ shape k p := by
  have h₁ : (k:ℝ) < p := by exact_mod_cast hp
  have h₂ : (0:ℝ) < p := (Nat.cast_nonneg _).trans_lt h₁
  exact Nat.ceil_pos.mpr (by positivity)

lemma shape_le (r : Frame A k s a) (hp : p ∈ s) : shape k p ≤ A := by
  have hl := (r.bounds p hp).2.1
  have h₁ : (k:ℝ) < p := by exact_mod_cast hl
  rw [shape,Nat.ceil_le,div_le_iff₀ (by linarith)]
  have hv : (4:ℝ)*p ≤ A*((p-k:ℕ):ℝ) := by exact_mod_cast (r.room p hp).space
  rwa [Nat.cast_sub hl.le] at hv

lemma room (r : Frame A k s a) (hp : p ∈ s) : Room (shape k p) k p := by
  have hl := (r.bounds p hp).2.1
  have h₁ : (k:ℝ) < p := by exact_mod_cast hl
  refine ⟨shape_pos hl, (Nat.mul_le_mul_left _ (shape_le r hp)).trans (r.room p hp).size,?_⟩
  have hv : (4:ℝ)*p ≤ shape k p * ((p-k:ℕ):ℝ) := by
    rw [Nat.cast_sub hl.le,← div_le_iff₀ (by linarith)]
    exact Nat.le_ceil _
  exact_mod_cast hv

lemma shape_depth (hp : k < p) : log (shape k p:ℝ) ≤ 2 + depth k p := by
  have h₁ : (k:ℝ) < p := by exact_mod_cast hp
  have h₂ : (0:ℝ) < p := (Nat.cast_nonneg _).trans_lt h₁
  have h₃ := shape_pos hp
  have ht : 1 ≤ (p:ℝ)/(p-k:ℝ) :=
    (one_le_div (by linarith)).mpr (by linarith)
  have hb : (shape k p:ℝ) < 4*(p:ℝ)/(p-k:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  rw [mul_div_assoc] at hb
  apply (log_le_log (by positivity : 0 < (shape k p:ℝ))
    (show (shape k p:ℝ) ≤ 5*((p:ℝ)/(p-k:ℝ)) by linarith)).trans
  rw [log_mul (by norm_num) (by positivity)]
  have hlog : log 5 ≤ 2 := by
    rw [log_le_iff_le_exp (by norm_num), show (2:ℝ) = (2:ℕ)*1 by norm_num,exp_nat_mul]
    exact (show (5:ℝ) ≤ (5/2)^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  exact add_le_add_left hlog _

lemma rho_le (r : Frame A k s a) (hp : p ∈ s) : rho (shape k p) ≤ rho A := by
  have hs := shape_le r hp
  have ht := shape_pos (r.bounds p hp).2.1
  rw [rho,rho,sub_le_sub_iff_left,radius,radius]
  gcongr

lemma mass_lower (h : Ready k) (hm : 32 ≤ M) : (k:ℝ)/8 ≤ exponent k M := by
  have hs : ((smallPart k M):ℝ)*(modulus (primes k M):ℝ) =
      (modulus (primeWindow k):ℝ) := by
    rw [← Nat.cast_mul,smallPart,modulus,modulus,Finset.prod_sdiff (subset k M)]
  have hp : 0 < ((smallPart k M):ℝ) := by
    unfold smallPart
    exact_mod_cast Finset.prod_pos (s:=primeWindow k \ primes k M) (f:=id)
      (fun _ h => (mem_primeWindow.mp (Finset.mem_sdiff.mp h).1).2.2.pos)
  have hw := h.window_mass
  rw [← hs,log_mul hp.ne' (exponent_pos k M).ne'] at hw
  have hu := log_le_log hp (upper_part (by omega : 1 ≤ M))
  rw [log_exp] at hu
  have hv : (k:ℝ)/M ≤ k/32 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hm)

  unfold exponent
  rw [show 4*(1/(M:ℝ))*k = 4*((k:ℝ)/M) by ring] at hu
  linarith

lemma depth_bound (h : Ready k) (hm : 32 ≤ M) :
    (∑ p ∈ primes k M, depth k p) ≤ 17 * (primes k M).card := by
  have hk := h.pos
  have hl : log (2*(k:ℝ)) ≤ 2 * log k := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [h.one,log_two_lt_d9]
  have hc := (mass_lower h hm).trans ((exponent_card k M).trans
    (mul_le_mul_of_nonneg_left hl (by positivity)))
  refine first_levels (K := k) (zero_lt_one.trans_le h.one) ?_ (by linarith only [hc]) ?_
  · intro p hp
    have hpk := (mem_primeWindow.mp (subset k M hp)).1
    exact log_le_log (by positivity) (by exact_mod_cast hpk.le)
  · intro j
    exact (level (subset k M) j).trans (by gcongr; norm_num)

end Erdos451.Rates.Weighted
