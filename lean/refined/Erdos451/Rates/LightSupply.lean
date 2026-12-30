module

public import Erdos451.Rates.Totals

/-!
# Arithmetic labels with the weighted sum bound
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates

namespace Wide
open Arithmetic OAI.NumberTheory.ABC.Effective Real Finset MvPolynomial

def LightSupply : Prop :=
 ∀ {P : Params} {m B r : ℕ} {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
   {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
   {s : Finset ℕ} {c : ℕ → ℕ} {S : Finset ℤ},
   2 ≤ m → 1 ≤ B → 2 ≤ r → m ≤ P.s → B ≤ P.k → r ≤ P.s → Fintype.card β ≤ P.k →
   (∀ b i, (a b i).natAbs ≤ B) → (∀ b, a b (j b) ≠ 0) →
   (∀ h : Fin r → ℤ, h ≠ 0 → (∀ i, (h i).natAbs ≤ B) → ∃ b, a b = h) →
   F ≠ 0 → (F.totalDegree : ℝ) ≤ P.X →
   F.totalDegree + r^2 * (2*B+1)^2 < S.card →
   (∀ p ∈ s, Nat.Prime p) →
   (∀ z ∈ S, ∃ h : ℕ → ℤ,
        (∀ p ∈ s, (h p).natAbs ≤ B ∧ z ≡ (c p : ℤ) * h p [ZMOD (p : ℤ)]) ∧
        ∑ p ∈ s, log (1 + ((h p).natAbs : ℝ)) * log (p : ℝ) ≤
          360 * log ((∏ p ∈ s, p : ℕ) : ℝ)) →
   (∀ z ∈ S, |(z : ℝ)| ≤ ((∏ p ∈ s, p : ℕ) : ℝ) ^ (1 - 1 / (m : ℝ))) →
   P.H = (1 - 1 / (2*(m : ℝ))) * Real.log ((∏ p ∈ s, p : ℕ) : ℝ) →
   ∃ L : Labels P m r β a j F, Light a L.G


/-- Supply all arithmetic labels from a sufficiently large residue cluster. -/
theorem light_supply : LightSupply := by
  intro P m B r β _ _ _ a j F s c S hm hB hr hms hBs hrs hb ha hj hall hf hd hsize hs hz hx hH
  obtain ⟨x,hxS,hxF,hsep⟩ := choose_point (m := B) hf (S := fun _ => S)
    (fun _ => by simpa only [Fintype.card_fin] using hsize)
  obtain ⟨w,hw⟩ := light_assignment (j := j) (c := c) hr hB hall hs (fun i => hz _ (hxS i))
  have hR : 0 < ((∏ p ∈ s, p : ℕ) : ℝ) := by
    exact_mod_cast (prod_pos (s := s) (f := id) (fun p hp => (hs p hp).pos))
  obtain ⟨l,hl,hk,hk',ht⟩ := lengths w hm hB hr hms hBs ha hj hsep hR hH
    (fun i => hx _ (hxS i))
  choose z v hzF _hsep hrel hc hbound using replacement w hBs hrs hb ha hf hd
  let y := fun t : P.Label => Option.elim t x z
  let val := fun t : P.Label => Option.elim t (original w) v
  have hlen (u) : l u ≤ P.k := by
    obtain ⟨b,_|i⟩ := u
    · exact hk' b
    · exact (Nat.le_add_right _ _).trans (hk b i)
  obtain ⟨E⟩ := encode (P := P) (v := val) hl hlen ht hc hbound
  refine ⟨{
    nonzero := hj
    y := y
    avoids := ?_
    len := l
    len_pos := hl
    len_bound := hk
    core_len := hk'
    radix := E.radix
    digit := E.digit
    radix_height := E.radix_height
    digit_height := E.digit_height
    radix_small := E.radix_small
    digit_small := E.digit_small
    radix_congr := E.radix_congr
    digit_congr := E.digit_congr
    G := w.core
    positive := w.positive
    coprime := w.coprime
    saving := ?_
    recovers := ?_
    relation := ?_
  },hw⟩
  · rintro (_|ℓ)
    · exact hxF
    · exact hzF ℓ
  · have hsum : (∑ b, log (w.core b : ℝ)) = log ((∏ p ∈ s, p : ℕ) : ℝ) := by
      rw [← Real.log_prod (fun b _ => (Nat.cast_ne_zero.mpr (w.positive b).ne')),
        ← Nat.cast_prod]
      exact congrArg (fun n : ℕ => log (n : ℝ)) w.total
    rw [hsum]
    exact mass_saving P hm (log_natCast_nonneg _) hH
  · intro b
    exact E.value none (b,none)
  · intro t b i
    simp only [E.value]
    cases t with
    | none => exact first_relation w b i
    | some ℓ => exact hrel ℓ b i

end Wide

end Erdos451.Rates
