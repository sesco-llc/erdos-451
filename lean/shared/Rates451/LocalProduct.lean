module

public import Rates451.Shape

@[expose] public section

/-!
# Tests with different widths at different primes
-/
noncomputable section
namespace Erdos451.Rates.Weighted
open Finset Real Fourier

def mass (k : ℕ) (s : Finset ℕ) (h : s → ℤ) : ℂ :=
  ∏ p : s, weight (shape k p.val) k p.val (h p)

def trial (k : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) : ℂ :=
  ∏ p : s, localSum (shape k p.val) k p.val (a p.val * m)

theorem trial_expansion (k : ℕ) (s : Finset ℕ) (a : ℕ → ℕ) (m : ℕ) :
    trial k s a m =
    ∑ h ∈ words s, phase (m*freq s a h) * mass k s h := by
  let f (p : s) (h : ℤ) :=
    phase (((a p.val*m:ℕ):ℝ)*h/p.val) * weight (shape k p.val) k p.val h
  have he := prod_univ_sum (fun p : s => labels p.val) f
  change (∏ p : s, ∑ i ∈ labels p.val, f p i) = _
  rw [he]
  apply sum_congr rfl
  intro h _
  rw [freq,mul_sum,phase_sum,mass,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  dsimp [f]
  congr 2
  rw [Nat.cast_mul]
  ring

variable {A k : ℕ} {s : Finset ℕ} {a : ℕ → ℕ}

theorem hit {m : ℕ} (r : Frame A k s a) (ht : trial k s a m ≠ 0) :
    ∀ p ∈ s, k < a p * m % p := by
  intro p hp
  by_contra! he
  apply ht
  exact prod_eq_zero (mem_univ (⟨p,hp⟩:s)) ((room r hp).local_vanish he)

lemma zero_mass (r : Frame A k s a) : mass k s 0 = 1 :=
  prod_eq_one fun p _ => (room r p.property).constant

end Erdos451.Rates.Weighted
