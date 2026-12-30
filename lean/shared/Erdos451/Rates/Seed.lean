/-
Adapted from openai/math d8a83e95f2784780115951f4e26343f0de305676.
Copyright OpenAI. Distributed under the Apache 2.0 license in verification/upstream/LICENSE-math.
Changes specialize the estimates to short integral direction profiles.
-/
module

public import Rates451.AxisExtract
public import Erdos451.Rates.Contact
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Extraction
public import OAI.NumberTheory.ABC.Zero.Main
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.ExceptionalPolynomial
import Mathlib.Tactic.Positivity
import OAI.NumberTheory.ABC.Witt.Bounds

/-!
# A uniform projection and an input scale divisible by the chosen unit
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates

open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Effective
open Filter MvPolynomial
open JetCount
open Fintype (card)

/-- Project the high-index locus at the standard radius and retain enough
room for extraction at any larger coefficient radius. -/
lemma project_seed {α β : Type} [Nonempty α] [Fintype α] [DecidableEq α]
    {E T₀ p s : ℕ} [Fact p.Prime] [NeZero s]
    {M : β → (Matrix α α (W p s (ZMod p)))ˣ} {eps : β → ℝ}
    (hT : s^3 ≤ T₀) (hp : (Zero.rise (card α))^[s - 1] T₀ < p)
    {f : WP α s (ZMod p)} (hn : f ≠ 0)
    (hf : Axis.Target E M eps (2 * (1 / (s:ℝ)^3)) (T₀ * (p : ℝ) ^ (s - 1)) f) :
    ∃ g, g ≠ 0 ∧ g.IsHomogeneous ((Zero.rise (card α))^[s - 1] T₀) ∧
      Axis.Avoid E T₀ M eps (1 / (s:ℝ)^3) g := by
  let S := {z | Low (wt p) ((p : ℝ) ^ (s - 1)) (shift (p := p) z f)}
  obtain ⟨q, hq, hd, hz⟩ := Zero.project (S := S) (s - 1) T₀
    (Nat.sub_lt (NeZero.pos s) zero_lt_one) hp ⟨hn, hf.deg, fun _ h => h⟩
  obtain ⟨g, hg, hgd, hv⟩ := homogeneous_avoid hq hd
    (by rw [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt]; exact hp)
  refine ⟨g, hg, hgd, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hv _ hx
  have hm : (fun i => W.teich c * x i) ∉ S := fun h => hc (by
    have eq : c • (W.base ∘ x) = fun i => (W.teich c * x i).slot 0 := by
      funext i
      rw [← W.base_apply, map_mul]
      simp [W.base_apply]
    rw [eq]
    exact hz _ h)
  have hr : (p : ℝ) ^ (s - 1) ≤ 1 / (s:ℝ)^3 * (T₀ * (p : ℝ) ^ (s - 1)) := by
    rw [← mul_assoc,one_div,inv_mul_eq_div]
    apply le_mul_of_one_le_left (by positivity)
    have hs := NeZero.pos s
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast hT)
  obtain ⟨f', htarget, hne⟩ := hf.extract (x := x) (W.teich c)
    (fun h => hm (fun i hi => hr.trans (h i hi)))
  rintro _ ⟨k, rfl⟩
  rw [Nat.cast_mul, mul_comm (T₀ : ℝ), mul_assoc]
  exact ⟨f' ^ k, htarget.pow _, by rw [map_pow]; exact pow_ne_zero _ hne⟩
open Sampling Real

variable {β : Type} [Fintype β]

lemma seeded {m r E p : ℕ} [Fact p.Prime] (hseed : WeightedSeed) (hr : 2 ≤ r)
    (hm : 0 < m) (hp : E < p) (hh : r ≤ ceilOdd m)
    (hw : 2*(E+(m+1))*(r*(10*E+2)) ≤ (m+1)^3)
    (a : β → Fin r → ℤ) (ha : ∑ b, exp (-2*expense (a b)) ≤ (4:ℝ)^r)
    (M : β → (Matrix (Fin r) (Fin r) (W p (m+1) (ZMod p)))ˣ) :
    ∃ f, f ≠ 0 ∧ Axis.Target E M (fun b => loss (a b)) (2*(1 / (↑(m+1) : ℝ)^3))
        (Price.scale r m * (p : ℝ)^m) f := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  choose i hi using fun j : Fin r => exists_ne j
  obtain ⟨f,hf,hd,ht⟩ := hseed (m:=m) hm (by simpa using hr : 2 ≤ card (Fin r))
    (fun b : β × Fin r => M b.1) (fun b => i b.2) Prod.snd (fun b => hi b.2)
    (fun b => allowance m (a b.1))
    (fun b => by simpa only [Fintype.card_fin] using allowance_pos (m:=m) (a b.1))
    (by simpa only [Fintype.card_fin] using allowance_sum (m:=m) a hr ha)
  rw [Fintype.card_fin] at hd
  have he : (Price.scale r m : ℝ) * (p:ℝ)^m = degreeCap m p r := by
    unfold Price.scale degreeCap
    push_cast
    ring
  rw [he]
  refine ⟨f,hf,hd,?_⟩
  intro b u hu σ w h₀ G Y Δ hG hΔ t
  obtain ⟨j,hj⟩ := pattern_eq hu
  have hl : Low (baseWt (i j))
      (degreeCap m p r - 3 * allowance m (a b) * (((m+1)^3 * p^m : ℕ) : ℝ))
      (share p (i j) u (pull (M b).val f)) := by
    rw [hj]
    simpa only [Fintype.card_fin] using ht (b,j)
  have hnd : ¬ p ∣ u (i j) := by
    intro hdv
    have ht' : 0 < u (i j) := by simp [hj,hi j]
    exact hp.not_ge ((Nat.le_of_dvd ht' hdv).trans (hu.1 _))
  refine Low.mono (d:=degreeCap m p r - 3 * allowance m (a b) * (((m+1)^3 * p^m : ℕ) : ℝ)) ?_ ?_
  · exact stability (k:=E+(m+1)) hnd hl
      (fun j => by have := hu.1 j; omega) h₀ hG (by rw [Nat.cast_add]; exact hΔ)
  · rw [Fintype.card_fin]
    exact contact_order hr hh hw _ hu

lemma seed_avoidance {r p s E T₀ d : ℕ} [Fact p.Prime] [NeZero s]
    (hs : 1 < s) (hp : E < p) (hp' : d < p)
    (hr : 2 ≤ r) (hseed : WeightedSeed) (hh : r ≤ ceilOdd (s-1))
    (hbase : T₀ = Price.scale r (s-1)) (hT : s^3 ≤ T₀)
    (hd : d = (Zero.rise r)^[s - 1] T₀)
    (hw : 2*(E+s)*(r*(10*E+2)) ≤ s^3)
    (a : β → Fin r → ℤ) (ha : ∑ b, exp (-2*expense (a b)) ≤ (4:ℝ)^r)
    (M : β → (Matrix (Fin r) (Fin r) (W p s (ZMod p)))ˣ) :
    ∃ g, g ≠ 0 ∧ g.IsHomogeneous d ∧
      Axis.Avoid E T₀ M (fun b => loss (a b)) (1 / (s:ℝ)^3) g := by
  subst d T₀
  have : NeZero r := ⟨by omega⟩
  cases s with
  | zero => omega
  | succ m =>
    obtain ⟨f,hf,ht⟩ := seeded hseed hr (by omega) hp hh hw a ha M
    simpa only [Fintype.card_fin] using
      project_seed hT (by simpa only [Fintype.card_fin] using hp') hf ht

end Erdos451.Rates
