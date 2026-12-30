module

public import Erdos451.Rates.Digits
public import Erdos451.Rates.Frame
public import Rates451.DegreeBounds
public import Erdos451.Rates.Weights

/-!
# A probe plan adapted to simultaneous direction factors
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
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

def index {β : Type} {r : ℕ} (b : β) (i : Fin r) : β × Fin r := (b,i)

namespace Labels

variable {P : Params} {m r E U d : ℕ} {β : Type} [Fintype β] [DecidableEq β]
  {a : β → Fin r → ℤ} {j : β → Fin r} {F : MvPolynomial (Fin r) ℚ}
  (L : Labels P m r β a j F)

/-- Each quotient occurs once, and its common factor occurs once
precisely away from the distinguished coordinate. -/
def multiplicity (j : β → Fin r) (u : Factor β r) (x : β × Fin r) : ℕ :=
  (if u = (x.1,some x.2) then 1 else 0) +
    if u = (x.1,none) then if x.2 = j x.1 then 0 else 1 else 0

omit [Fintype β] in
lemma mult_le (he : 0 < E) (u : Factor β r) (x : β × Fin r) :
    multiplicity j u x ≤ E := by
  rcases u with ⟨b,_|i⟩ <;> simp [multiplicity] <;> split_ifs <;> omega

lemma budget (x : β × Fin r) :
    ∑ u, multiplicity j u x * L.len u ≤ P.k := by
  simp only [multiplicity, add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact L.len_bound x.1 x.2

def plan (he : 0 < E) :
    WeightedPlan (index (β:=β) (r:=r)) (Factor β r) (Axis β r P.k) E P.k where
  loss := fun b => loss (a b)
  loss_nn := fun _ => loss_nonneg _
  mult := multiplicity j
  mult_le := mult_le he
  len := L.len
  len_pos := L.len_pos
  budget := L.budget
  g := L.decoder
  deg := L.decoder_degree

variable (he : 0 < E)

lemma val_normal (t : P.Label) (b : β) (i : Fin r) :
    (L.plan he).val (L.point t) (index b i) = normal (a b) (j b) (L.y t) i := by
  simp only [WeightedPlan.val,WeightedPlan.a,plan,multiplicity,index,pow_add,Finset.prod_mul_distrib]
  simp only [apply_ite,pow_zero,pow_one,Finset.prod_ite_eq',Finset.mem_univ,↓reduceIte]
  simp [aeval_eq_eval,L.decode]
  simpa [normal] using L.relation t b i

lemma mass_core (b : β) : (L.plan he).mass b (b,none) = r-1 := by
  simp [WeightedPlan.mass,plan,multiplicity,index]
  have heq : ∀ i : Fin r, (if i = j b then (0:ℕ) else 1) =
      if i ≠ j b then 1 else 0 := by intro i; split <;> simp_all
  simp_rw [heq]
  rw [← Finset.sum_filter,show (Finset.univ.filter fun i => i ≠ j b) =
      Finset.univ.erase (j b) by ext; simp]
  simp [Finset.card_erase_of_mem]

end Labels

end Erdos451.Rates
