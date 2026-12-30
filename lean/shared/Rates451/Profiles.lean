module

public import Rates451.Average

@[expose] public section

/-!
# Heights of the residue labels in a difference
-/

noncomputable section
namespace Erdos451.Rates.Weighted
open Finset Real Fourier

variable {s : Finset ℕ} {k p A M T B : ℕ} {a : ℕ → ℕ}

lemma length_sub (u v : ℤ) : length (u-v) ≤ length u + length v := by
  have he : ((u-v).natAbs:ℝ) ≤ u.natAbs + (v.natAbs:ℝ) := by
    rw [← abs_int,← abs_int,← abs_int,Int.cast_sub]
    exact abs_sub _ _
  rw [length,length,length,← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) u.natAbs) (Nat.cast_nonneg (α:=ℝ) v.natAbs)]

lemma modulus_card (r : Frame A k s a) :
    s.card * log (k:ℝ) ≤ log (modulus s:ℝ) := by
  have hk := r.two
  rw [← log_pow]
  exact log_le_log (by positivity) r.mod_lower

lemma weight_bound (r : Frame A k s a) {g h : s → ℤ} (hg : Short s g) (hh : Short s h) :
    ∑ p : s, length (h p - g p)*log (p.val:ℝ) ≤ 360 * log (modulus s:ℝ) := by
  have ht := r.two
  have hk : (2:ℝ) ≤ k := by exact_mod_cast ht
  calc
    _ ≤ ∑ p : s, (length (h p) + length (g p))*(2 * log (k:ℝ)) := by
      apply sum_le_sum
      intro p _
      have hu : (p.val:ℝ) ≤ 2*k := by exact_mod_cast (r.bounds p.val p.property).2.2.le
      have hp : 0 < (p.val:ℝ) := by exact_mod_cast (r.prime p.property).pos
      have hv := log_le_log hp hu
      rw [log_mul (by norm_num) (by positivity)] at hv
      exact mul_le_mul (length_sub _ _) (by linarith [log_le_log (by norm_num) hk])
        (log_natCast_nonneg _) (add_nonneg (length_nonneg _) (length_nonneg _))
    _ = (size s h + size s g)*(2*log k) := by rw [← Finset.sum_mul,Finset.sum_add_distrib,size,size]
    _ ≤ (90*s.card + 90*(s.card:ℝ)) * (2*log k) :=
      mul_le_mul_of_nonneg_right (add_le_add hh hg) (by have := log_natCast_nonneg k; positivity)
    _ ≤ _ := by
      linarith only [modulus_card r,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.card) (log_natCast_nonneg k)]

def Profile (s : Finset ℕ) (c : ℕ → ℕ) (B : ℕ) (z : ℤ) : Prop :=
  ∃ h : ℕ → ℤ, (∀ p ∈ s, (h p).natAbs ≤ B ∧ z ≡ (c p : ℤ) * h p [ZMOD (p : ℤ)]) ∧
    ∑ p ∈ s, log (1 + ((h p).natAbs : ℝ)) * log (p : ℝ) ≤
      360 * log (modulus s:ℝ)

lemma profile (r : Frame A k s a) {h g : s → ℤ}
    (hh : Short s h) (hg : Short s g) (he : bucket T h = bucket T g) :
    Profile s (unit s a) (2*T) (lift s a h - lift s a g) := by
  let v (p : ℕ) := if hp : p ∈ s then h ⟨p,hp⟩ - g ⟨p,hp⟩ else 0
  refine ⟨v,?_,?_⟩
  · intro p hp
    dsimp [v]
    rw [dite_eq_left hp]
    exact ⟨retain_diff (congrFun he ⟨p,hp⟩),lift_mod_sub a h g ⟨p,hp⟩⟩
  · rw [← Finset.sum_attach]
    have hsum := weight_bound r hg hh
    rw [Finset.attach_eq_univ]
    convert hsum using 1
    exact sum_congr rfl fun p _ => by simp [v,length]

end Erdos451.Rates.Weighted
