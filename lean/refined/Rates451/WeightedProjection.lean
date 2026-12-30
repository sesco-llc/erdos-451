module

public import Rates451.Binary
public import Erdos451.Rates.Costs
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Concentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A double-exponential bound for repeated projection
-/

@[expose] public section
namespace Erdos451.Rates.Ceiling

open OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount

variable {x a r m s B : ℕ}

lemma jump_iter (h : Twin x a) (t : ℕ) : Twin (jump^[t] x) (a+2*t) := by
  induction t with
  | zero => simpa using h
  | succ t ht =>
    rw [Function.iterate_succ_apply']
    exact (ht.succ.mul ht).up (by omega)

lemma rise_step (h : Twin x a) (r : ℕ) : Twin (rise r x) (a+3*r+4) := by
  exact (((Bit.refl 2).mul (Bit.refl r).succ).asTwin.mul (jump_iter h r)).up (by omega)

lemma rise_iter (h : Twin x a) (r t : ℕ) :
    Twin ((rise r)^[t] x) (a+(3*r+4)*t) := by
  induction t with
  | zero => simpa using h
  | succ t ht =>
    rw [Function.iterate_succ_apply']
    exact (rise_step ht r).up (by rw [Nat.mul_succ]; omega)

lemma unit_cap (hr : 40000*m ≤ s) :
    Bit (Price.unit m s) (6*s+12) := by
  have hn := (Bit.refl s).trans hr
  have ho : Sampling.ceilOdd (s-1) ≤ s := by
    apply Nat.ceil_le.mpr
    exact oddH_le.trans (by exact_mod_cast Nat.sub_le _ _)
  have hm := ((Bit.refl s).trans (Nat.sub_le s 1)).succ
  have hu := ((Bit.refl s).trans ho).add (Bit.nat (by decide : 33 ≤ 2^6))
  exact ((hn.mul hu).mul (hm.pow 3)).up (by omega)

lemma degree_cap (hr : 40000*m ≤ s) (hs : 1 ≤ s) :
    Twin (Price.degree m s) (32*s^2) := by
  refine (rise_iter (unit_cap hr).asTwin (40000*m) (s-1)).up ?_
  have hu := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hr) 4) (Nat.sub_le s 1)
  nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) s]

lemma digit_cap (s : ℕ) :
    Twin (2^(4000 * Price.digits s ^ 10000)) (12+2*s^300*10000) := by
  have hv : Bit (Price.digits s) (2*s^300) := Bit.nat le_rfl
  have hu := (Bit.nat (by decide : 4000 ≤ 2^12)).mul (hv.pow 10000)
  exact (Bit.nat (a:=4000*Price.digits s^10000) le_rfl).up hu

end Erdos451.Rates.Ceiling
