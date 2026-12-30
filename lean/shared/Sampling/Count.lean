module

public import Sampling.Degree
import all OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Exponents
import OAI.NumberTheory.ABC.Count.Main
import OAI.NumberTheory.ABC.Witt.Bounds
import OAI.NumberTheory.ABC.Witt.WeightsSupport

/-!
# Simultaneous tests with nonuniform deviation budgets

The solution uses the homogeneous-system lemma of openai/math. Both the
pullback and the shared-factor substitution are tested at each direction.
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Sampling

open OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial Real

variable {α β K : Type} [Fintype α] [Fintype β] [DecidableEq α] [Field K]
  {m p R : ℕ} [Fact p.Prime] [CharP K p]

lemma simultaneous (hR : 0 < R) (hsize : m^2*p^m ≤ R)
    (hn : 2 ≤ Fintype.card α) (M : β → (Matrix α α (W p (m+1) K))ˣ)
    (i j : β → α) (L : β → ℝ)
    (hL : (∑ b, exp (32 * (Fintype.card α:ℝ) + 4 * ceilOdd m - L b / 4)) < 1/2) :
    ∃ f, f ≠ 0 ∧ Deg (wt p) (cap m R (Fintype.card α)) f ∧
      ∀ b t, OnSupp (fun e => regular p R (L b) (above e))
        (testFrame (M b).val (i b) (j b) t f) := by
  classical
  obtain ⟨cut,g,hg,ht⟩ := moment (Fact.out (p:=p.Prime)).pos hR hsize hn
  obtain ⟨ok,ho,hr,ha⟩ := good_card hn hR ht
  obtain ⟨U,hcu,hu⟩ := box ok R
  let ι := (Σ b : β, ↥(badCells p R g (i b) (L b))) × Bool
  have hcard : Fintype.card ι < U.card := hcu.symm ▸ combined_bound i L hR hn ht hL ha
  let forms : ι → WP α (m+1) K →ₗ[K] K := fun x =>
    (lcoeff K (plug x.1.2.val)).comp
      (testFrame (M x.1.1).val (i x.1.1) (j x.1.1) x.2).toLinearMap
  obtain ⟨f,hf,hsupp,hkill⟩ := OAI.NumberTheory.ABC.Count.solve hcard forms
  have hfwt : Deg (wt p) (cap m R (Fintype.card α)) f := by
    intro e he
    obtain ⟨he',hb⟩ := (hu e).mp (hsupp he)
    exact input_degree (hr _ he') hb
  have hfen : Deg (en p) cut f := by
    intro e he
    rw [en_above]
    exact (hg _).mp (ho ((hu e).mp (hsupp he)).1)
  refine ⟨f,hf,hfwt,?_⟩
  intro b t e he
  have he' : Finsupp.weight (en p) e ≤ cut := test_energy (M b).val (i b) (j b) t hfen e he
  rw [en_above, ← hg] at he'
  by_contra h
  obtain ⟨hw,hw'⟩ := test_degree (M b).val (i b) (j b) t (cap_nonneg _ _ _) hfwt
  have hb : ∀ a : α, e (a,0) < lengthBound (Fintype.card α) (ceilOdd m) R := by
    intro a
    have hh := (nsmul_le_weight (wt_nonneg p) e (a,0)).trans (hw e he)
    rw [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one] at hh
    rw [lengthBound, Nat.lt_succ_iff]
    unfold cap at hh
    exact_mod_cast hh
  let u : Labels α m R := fun a => ⟨_,hb a⟩
  have hu' : (above e, u) ∈ badCells p R g (i b) (L b) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he',Finset.mem_univ _⟩,h,
      off_limit _ (hw' e he) u (fun _ => rfl)⟩
  have hid : plug (above e,u) = e := by
    ext ⟨a,k⟩
    cases k using Fin.cases <;> simp [plug,u,above]
  have hv := hkill (⟨b,⟨(above e,u),hu'⟩⟩,t)
  change (testFrame (M b).val (i b) (j b) t f).coeff (plug (above e,u)) = 0 at hv
  rw [hid] at hv
  exact mem_support_iff.mp he hv

end Erdos451.Rates.Sampling

