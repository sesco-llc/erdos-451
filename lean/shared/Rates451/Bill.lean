module

public import Rates451.LocalProduct

@[expose] public section

/-!
# Summing products over the large labels
-/

noncomputable section
namespace Erdos451.Rates.Weighted
open Finset Real Fourier

variable {A k T p : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {η : ℝ} {h : s → ℤ}

def totalCost (A T : ℕ) : ℝ := 1 + 8*(A:ℝ)^2 / (T+1)

def bill (k : ℕ) (s : Finset ℕ) (b : s → ℤ) : ℝ :=
  ∏ p : s, cost (shape k p.val) k p.val (b p)

lemma cost_one (A T : ℕ) : 1 ≤ totalCost A T :=
  le_add_of_nonneg_right (by positivity)

lemma nonneg (r : Frame A k s a) (b : s → ℤ) : 0 ≤ bill k s b :=
  prod_nonneg fun p _ => cost_nonneg (room r p.property).pos _ _ _

lemma local_bound (r : Frame A k s a) (hp : p ∈ s) (T : ℕ) :
    ∑ j ∈ large p T, cost (shape k p) k p j ≤ totalCost A T := by
  apply ((room r hp).local_mass T).trans
  unfold total totalCost
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (quotient (room r hp).pos).trans (by have := shape_le r hp; gcongr)

lemma label_price (r : Frame A k s a) (hp : p ∈ s) {u : ℤ} (hh : u ∈ labels p) (T : ℕ) :
    ‖weight (shape k p) k p u‖ ≤
    (if u=0 then 1 else rho A) * cost (shape k p) k p (retain T u) := by
  apply ((room r hp).label_cost hh T).trans
  apply mul_le_mul_of_nonneg_right _ (cost_nonneg (room r hp).pos _ _ _)
  split
  · exact le_rfl
  · exact rho_le r hp

theorem price_sum (r : Frame A k s a) (T : ℕ) :
    ∑ b ∈ buckets T s, bill k s b ≤ (totalCost A T)^s.card := by
  have he := prod_univ_sum (fun p : s => large p.val T) (fun p h => cost (shape k p.val) k p.val h)
  have hd : ∏ _p : s, totalCost A T = (totalCost A T)^s.card := by simp
  unfold buckets bill
  rw [← he,← hd]
  apply prod_le_prod₀
  · exact fun p _ => sum_nonneg fun _ _ => cost_nonneg (room r p.property).pos _ _ _
  · exact fun p _ => local_bound r p.property T

theorem amp_product (r : Frame A k s a) (hh : h ∈ words s) (T : ℕ) :
    ‖mass k s h‖ ≤ (rho A)^(support s h).card * bill k s (bucket T h) := by
  have he : (∏ p : s, if h p = 0 then 1 else rho A) = (rho A)^(support s h).card := by
    rw [prod_ite,prod_const,prod_const,one_pow,one_mul]
    rfl
  rw [mass,norm_prod,← he,bill,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun p _ => label_price r p.property (mem_words hh p) T)

theorem amp_near (r : Frame A k s a) (he : 0 < η)
    (hh : h ∈ words s) (hn : h ≠ 0) (hc : Near s a η h) (T : ℕ) :
    ‖mass k s h‖ ≤ (base A η)^s.card * bill k s (bucket T h) :=
  (amp_product r hh T).trans (mul_le_mul_of_nonneg_right (r.saving he hh hn hc)
    (nonneg r _))

theorem amp_all (r : Frame A k s a) (hh : h ∈ words s) :
    ‖mass k s h‖ ≤ bill k s h := by
  have he : bucket 0 h = h := funext fun p => retain_zero (h p)
  have hb := amp_product r hh 0
  rw [he] at hb
  exact hb.trans (mul_le_of_le_one_left (nonneg r _)
    (pow_le_one₀ (rho_pos r.pos).le (rho_lt r.pos).le))

theorem amp_total (r : Frame A k s a) {U : Finset (s → ℤ)} (hw : U ⊆ words s) :
    ∑ h ∈ U, ‖mass k s h‖ ≤ (totalCost A 0)^s.card := by
  apply (sum_le_sum (fun h hh => amp_all r (hw hh))).trans
  apply le_trans _ (price_sum r 0)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => nonneg r _)
  intro h hh
  have he : bucket 0 h = h := funext fun p => retain_zero (h p)
  exact he ▸ bucket_mem 0 (hw hh)

end Erdos451.Rates.Weighted
