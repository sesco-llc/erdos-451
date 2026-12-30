module

public import Erdos451.Rates.Schedule
public import Rates451.Binary
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Concentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential choice of the Witt length for weighted directions
-/

@[expose] public section
namespace Erdos451.Rates.Harmonic

open Ceiling
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount

def power (m B : ℕ) := 2*(40000*m) + Nat.log 2 (2*B+1) + 101

def width (m B : ℕ) := 3^(power m B) + 1

lemma lower (m B : ℕ) :
    10^10 ≤ width m B ∧ 100*(40000*m)^2 ≤ width m B ∧ 2*B+1 ≤ width m B := by
  have h₂ : 1 < 3 := by decide
  have h : 40000*m ≤ 3^(40000*m) := Nat.lt_pow_self h₂ |>.le
  have ht : 100 * (40000*m)^2 ≤ 3^5 * (3^(40000*m))^2 := by
    gcongr
    norm_num
  have hu := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*B+1)).le
  refine ⟨?_,?_,?_⟩
  · apply le_trans (show 10^10 ≤ 3^22 by norm_num)
    apply le_trans _ (Nat.le_succ _)
    exact Nat.pow_le_pow_right (by decide) (by unfold power; omega)
  · rw [← pow_mul,← pow_add] at ht
    apply ht.trans
    apply le_trans _ (Nat.le_succ _)
    exact Nat.pow_le_pow_right (by decide) (by unfold power; omega)
  · apply hu.trans
    apply le_trans _ (Nat.le_succ _)
    unfold power
    gcongr <;> omega

set_option exponentiation.threshold 512 in
lemma frame_cap {r s B : ℕ} (hr : r ≤ s) (hb : 2*B+1 ≤ s) :
    (2*B+1)^r ≤ Price.digits s := by
  have hs : 1 ≤ s := by omega
  have hu : s*s ≤ s^300 := by
    rw [← sq]
    exact Nat.pow_le_pow_right hs (by decide)
  have ht : Bit (2*B+1) s := (Bit.refl s).trans hb
  have hv := (ht.pow r).up (show s*r ≤ 2*s^300 by
    have := Nat.mul_le_mul_left s hr
    omega)
  unfold Bit binary at hv
  exact hv

lemma card_bound {r s : ℕ} (h : 100*r^2 ≤ s) : r ≤ s := by
  have := Nat.le_self_pow (by decide : 2 ≠ 0) r
  omega

theorem fits : Fits width := by
  intro m B _ _
  obtain ⟨h₀,h₁,h₂⟩ := lower m B
  refine ⟨h₀,h₁,frame_cap (card_bound h₁) h₂,?_⟩
  have h := le_oddH (power m B)
  rw [width,Nat.add_sub_cancel,Sampling.ceilOdd]
  have ht : 2*(40000*m) ≤ power m B := by unfold power; omega
  have hv : (2:ℝ)*(40000*m) ≤ ↑(power m B) := by exact_mod_cast ht
  have hu := le_trans (show ((40000*m:ℕ):ℝ) ≤ 1/2 * ↑(power m B) by
    push_cast
    linarith) (h.trans (Nat.le_ceil _))
  exact_mod_cast hu

end Erdos451.Rates.Harmonic
