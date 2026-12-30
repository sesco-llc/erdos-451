module
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Binary bounds with the powers kept symbolic
-/

@[expose] public section
namespace Erdos451.Rates.Ceiling

@[irreducible] def binary (n : ℕ) := 2^n

def Bit (x a : ℕ) : Prop := x ≤ binary a
def Twin (x a : ℕ) : Prop := x ≤ binary (binary a)

variable {x y a b c : ℕ}

lemma binary_strict : StrictMono binary := by
  intro n m h
  unfold binary
  exact Nat.pow_lt_pow_right (by decide) h

lemma binary_self (a : ℕ) : a ≤ binary a := by
  unfold binary
  exact Nat.lt_two_pow_self.le

lemma binary_shift (a t : ℕ) : binary a + t ≤ binary (a+t) := by
  induction t with
  | zero => simp
  | succ t ht =>
    exact Nat.succ_le_of_lt (ht.trans_lt (binary_strict (by omega)))

lemma binary_mul (a b : ℕ) : binary a * binary b = binary (a+b) := by
  unfold binary
  rw [pow_add]

lemma binary_square (a : ℕ) : binary a + binary a = binary (a+1) := by
  unfold binary
  rw [pow_succ, mul_two]

lemma Bit.up (h : Bit x a) (hab : a ≤ b) : Bit x b :=
  Nat.le_trans h (binary_strict.monotone hab)

lemma Bit.trans (h : Bit x a) (hy : y ≤ x) : Bit y a := Nat.le_trans hy h

lemma Bit.refl (x : ℕ) : Bit x x := binary_self _

lemma Bit.ident (a : ℕ) : Bit (binary a) a := le_rfl

lemma Bit.nat (h : x ≤ 2^a) : Bit x a := by unfold Bit binary; exact h

lemma Bit.pow (h : Bit x a) (m : ℕ) : Bit (x^m) (a*m) := by
  unfold Bit binary at *
  rw [pow_mul]
  exact Nat.pow_le_pow_left h _

lemma Bit.mul (hx : Bit x a) (hy : Bit y b) : Bit (x*y) (a+b) :=
  (Nat.mul_le_mul hx hy).trans (binary_mul a b).le

lemma Bit.add (hx : Bit x a) (hy : Bit y b) : Bit (x+y) (max a b+1) :=
  (Nat.add_le_add (hx.up (le_max_left _ b)) (hy.up (le_max_right a _))).trans
    (binary_square _).le

lemma Bit.succ (hx : Bit x a) : Bit (x+1) (a+1) :=
  (Nat.add_le_add_right hx 1).trans (binary_shift a 1)

lemma Bit.asTwin (hx : Bit x a) : Twin x a := hx.up (binary_self a)

lemma Bit.log (hx : Bit x a) : Nat.log 2 x ≤ a := by
  have h := Nat.log_mono_right (b:=2) (show x ≤ binary a from hx)
  rwa [binary,Nat.log_pow (by decide)] at h

lemma Twin.up (h : Twin x a) (hab : a ≤ b) : Twin x b :=
  Nat.le_trans h (binary_strict.monotone (binary_strict.monotone hab))

lemma Twin.trans (h : Twin x a) (hy : y ≤ x) : Twin y a := Nat.le_trans hy h

lemma Twin.ident (a : ℕ) : Twin (binary (binary a)) a := le_rfl

lemma Twin.power (h : Twin x a) (hm : Bit y b) : Twin (x^y) (a+b) :=
  Bit.up (Bit.pow (a:=binary a) h y)
    ((Nat.mul_le_mul_left _ hm).trans (binary_mul a b).le)

lemma Twin.mul (hx : Twin x a) (hy : Twin y b) : Twin (x*y) (max a b+1) :=
  Bit.up (Bit.mul (a:=binary a) (b:=binary b) hx hy) ((Bit.ident a).add (Bit.ident b))

lemma Twin.add (hx : Twin x a) (hy : Twin y b) : Twin (x+y) (max a b+1) :=
  (Nat.add_le_add (hx.up (le_max_left _ b)) (hy.up (le_max_right a _))).trans
    ((binary_square _).le.trans (binary_strict.monotone (binary_shift _ 1)))

lemma Twin.succ (hx : Twin x a) : Twin (x+1) (a+1) :=
  Bit.up (Bit.succ (a:=binary a) hx) (binary_shift _ 1)

end Erdos451.Rates.Ceiling
