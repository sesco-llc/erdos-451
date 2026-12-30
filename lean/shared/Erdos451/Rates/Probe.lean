/-
Adapted from openai/math d8a83e95f2784780115951f4e26343f0de305676.
Copyright OpenAI. Distributed under the Apache 2.0 license in verification/upstream/LICENSE-math.
Changes specialize the estimates to short integral direction profiles.
-/
module

public import Rates451.Quota
public import Erdos451.Rates.Plan
public import Erdos451.Rates.Exception
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous certificates at the target and every replacement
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
open OAI.NumberTheory.Transcendence.PolyAction
open scoped Matrix

def order (P : Params) := ⌊P.σ.rho * P.T⌋₊

abbrev Col (P : Params) (β : Type) (r : ℕ) := Mon (Axis β r P.k) (order P)

namespace Labels

variable {P : Params} {m r E U d : ℕ} {β : Type} [Fintype β] [DecidableEq β]
  {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
  (L : Labels P m r β a j F) (he : 0 < E)

abbrev Row := (L.plan he).Row P.T (order P)

def probe (t : P.Label) (b : β) : Matrix (L.Row he) (Col P β r) ℤ :=
  (L.plan he).S P.T (order P) (L.point t) b

lemma disjoint (t : P.Label) (o b : β) (h : b ≠ o) (u : L.Row he) (c : Col P β r)
    (hu : L.probe he t o u c ≠ 0) (c' : Col P β r) :
    L.probe he t b u c' = 0 := by
  have hx : u.1 = o := by
    by_contra hn
    apply hu
    rw [probe,WeightedPlan.S_apply,ite_eq_right hn]
  rw [probe,WeightedPlan.S_apply,ite_eq_right (show u.1 ≠ b by exact hx ▸ h.symm)]

lemma probe_congr (ℓ : P.primes) (b : β) (u : L.Row he) (c : Col P β r) :
    (ℓ.val : ℤ) ∣ L.probe he none b u c - L.probe he (some ℓ) b u c := by
  let f := Int.castRingHom (ZMod ℓ.val)
  have h : f ∘ L.point none = f ∘ L.point (some ℓ) := by
    funext i
    change (L.point none i : ZMod ℓ.val) = L.point (some ℓ) i
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (dvd_pow_self _ (NeZero.ne P.s)) (L.congr ℓ i)
  have hq : (L.probe he none b).map f = (L.probe he (some ℓ) b).map f := by
    rw [probe,probe,WeightedPlan.S_map,WeightedPlan.S_map,h]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact congrFun (congrFun hq u) c

end Labels

variable {P : Params} {m r E U d : ℕ} {β : Type} [Fintype β] [DecidableEq β]
  {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
  (h : Schedule P m r (card β) E U d) (L : Labels P m r β a j F)

lemma rho_le (P : Params) : P.σ.rho ≤ 1 :=
  one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ P.one_le_s) |>.trans (by simp)

set_option maxHeartbeats 650000 in
lemma Schedule.certificates (w : Descent.Works (good P E U a j) P.s F)
    (hT : card (Axis β r P.k) ≤ P.T) (o : β) :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime), ∀ t,
      HasCert (fun i x => (L.point i x : W p P.s (ZMod p)))
        (fun i b => (L.probe h.cap_pos i b).map (Int.castRingHom (ZMod p))) o t
        (P.σ.Cstar * P.T * (p : ℝ) ^ (P.s - 1))
        (P.σ.rho * P.T * (p : ℝ) ^ (P.s - 1)) := by
  have hr := h.rank
  let hr' : NeZero r := ⟨by omega⟩
  refine (avoided w L).mono ?_
  rintro p ⟨hp,Q,⟨M,hM,hQ⟩,hn⟩
  refine ⟨hp,fun t => ?_⟩
  let R := W p P.s (ZMod p)
  let red := Int.castRingHom R
  let x (i) (u) := (L.y i u : R)
  have rel (i b) :
      (M b).val *ᵥ (fun u => red ((L.plan h.cap_pos).val (L.point i) (index b u))) = x i := by
    refine Eq.trans ?_ (hM b (x i))
    apply congrArg ((M b).val *ᵥ ·)
    funext u
    rw [L.val_normal]
    by_cases hh : u = j b <;> simp [red,normal,x,hh]
  have hx : eval (W.base ∘ x t) Q ≠ 0 := by
    simpa [Function.comp_def,x] using hn t
  have hd : (P.s : ℝ) + 3 ≤ P.σ.Cstar := by
    change (P.s : ℝ) + 3 ≤ (P.s : ℝ)^2
    nlinarith only [P.s_lo]
  have hred : W.base.comp red = Int.castRingHom (ZMod p) := Subsingleton.elim ..
  rw [mul_assoc,mul_assoc,← hred]
  exact (L.plan h.cap_pos).certificateAxis (R:=ℤ) (red:=red) (z:=L.point) (x:=x) (first:=o) (target:=t) hT (rho_le P) h.divides (L.quota_pattern h.cap_pos P.T) hQ rel hx
    (mul_le_mul_of_nonneg_right hd (by positivity)) le_rfl

end Erdos451.Rates
