module

public import Erdos451.ClusterChart

@[expose] public section

/-!
# Bounded clusters of integers with prescribed reductions

This is the small-integer lemma in the joint radical argument for
Erdős problem 451. The number of marked coordinates is fixed before
the set of primes is chosen. The theorem assumes only `MarkedBound`.
-/

noncomputable section

namespace Erdos451

namespace Cluster

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem charge_marked {w : ι → ℤ} {B : ℕ} {x : Option ι → ℤ}
    {C R δ : ℝ} {s : Finset ℕ} {c : ℕ → ℕ}
    (hn : 1 ≤ (Fintype.card ι : ℝ)) (hδ : 0 < δ)
    (hw : ∀ h : Option ι → ℤ, h ∈ labels B → chart w h = 0 → h = 0)
    (hs : ∀ p ∈ s, Nat.Prime p)
    (hc : ∀ p ∈ s, ¬ p ∣ c p)
    (hx : ∀ i, |(x i : ℝ)| ≤ R)
    (hz : ∀ i, ∀ p ∈ s, ∃ h : ℤ, h.natAbs ≤ B ∧
      x i ≡ (c p : ℤ) * h [ZMOD (p : ℤ)])
    (hd : chart w x ≠ 0) (ha : ∀ i, point w x i ∉ marks w B)
    (hm : (((marks w B).card : ℝ) - 1 - δ) * (∑ i, qHeight (point w x i)) ≤
      logMass (markedPrimes (marks w B) (point w x)) + C) :
    ((Fintype.card ι : ℝ) - 1) * logMass s ≤
      ((1 + δ) * (Fintype.card ι : ℝ) + 1) * Real.log ((scale w : ℝ) * R) +
        (Fintype.card ι : ℝ) * markCost (marks w B) +
        ((Fintype.card ι : ℝ) - 1) * logMass (Finset.range (scale w * B + 1)) + C := by
  let t := s.filter (fun p : ℕ => ¬ (p : ℤ) ∣ chart w x)
  let b := s.filter (fun p : ℕ => (p : ℤ) ∣ chart w x ∧ scale w * B < p)
  let u := Finset.range (scale w * B + 1)
  have hsum : logMass s ≤ logMass t + logMass b + logMass u := by
    have sub : s ⊆ t ∪ b ∪ u := by
      intro p hp
      by_cases hp' : (p : ℤ) ∣ chart w x
      · by_cases hp'' : scale w * B < p
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp, hp', hp''⟩))
        exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp, hp'⟩))
    exact (mass_mono sub).trans ((mass_union _ _).trans (add_le_add (mass_union _ _) le_rfl))
  have hprof (p : ℕ) (hp : p ∈ s) :
      ∃ h : Option ι → ℤ, h ∈ labels B ∧ ∀ i, x i ≡ (c p : ℤ) * h i [ZMOD (p : ℤ)] := by
    choose h hB he using fun i => hz i p hp
    exact ⟨h, mem_labels.mpr hB, he⟩
  have ht (i : ι) : t ⊆ finitePrimes (marks w B) (point w x i) := by
    intro p hp
    obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨h, hh, he⟩ := hprof _ hp
    exact hits w (hs _ hp) hh he hp' i (ha i)
  have hdR := abs_chart_le w x hx
  have hq (i : ι) : qHeight (point w x i) + logMass b ≤ Real.log ((scale w : ℝ) * R) := by
    have hR : 0 ≤ R := (abs_nonneg _).trans (hx none)
    have hle : R ≤ (scale w : ℝ) * R :=
      le_mul_of_one_le_left hR (by exact_mod_cast (show 1 ≤ scale w from scale_pos w))
    refine height_with_mass hd (point_eq w x i) ((hx _).trans hle) hdR b ?_
    intro p hp
    obtain ⟨hp, hp', hp''⟩ := Finset.mem_filter.mp hp
    obtain ⟨h, hh, he⟩ := hprof _ hp
    exact ⟨hs _ hp, divides_all w hw (hs _ hp) (hc _ hp) hp'' hh he hp' _, hp'⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hq i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at hh
  have hcount := marked_mass (marks w B) (point w x) (chart w x).natAbs t (den_subset w x hd) ht
  have hdl : Real.log ((chart w x).natAbs : ℝ) ≤ Real.log ((scale w : ℝ) * R) := by
    apply Real.log_le_log
    · exact_mod_cast Int.natAbs_pos.mpr hd
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact hdR
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1 + δ by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hn)
  have h₃ := mul_nonneg (show 0 ≤ 1 + δ * (Fintype.card ι : ℝ) by
    exact add_nonneg zero_le_one (mul_nonneg hδ.le (Nat.cast_nonneg _))) (mass_nonneg b)
  dsimp only [u] at h₂
  linarith only [hm, hcount, hdl, h₁, h₂, h₃]

private theorem mass_forced {m η L T C : ℝ} (hη : 0 < η) (hm : 6 < η * m)
    (hm' : 1 ≤ m) (hL : 0 ≤ L)
    (h : (m - 1) * L ≤ ((1 + η / 2) * m + 1) * (T + (1 - η) * L) + C) :
    L ≤ ((1 + η / 2) * m + 1) * T + C := by
  have hcoef : 1 ≤ m - 1 - ((1 + η / 2) * m + 1) * (1 - η) := by
    linarith only [hm, hη, mul_nonneg (sq_nonneg η) (zero_le_one.trans hm')]
  linarith only [h, mul_le_mul_of_nonneg_right hcoef hL]

private theorem box_card (K : ℝ) :
    ∃ M : ℕ, ∀ (S : Finset ℤ) (R : ℝ), 0 < R → Real.log R ≤ K →
      (∀ z ∈ S, |(z : ℝ)| ≤ R) → S.card ≤ M := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp K)
  refine ⟨(Finset.Icc (-(n : ℤ)) (n : ℤ)).card, fun S R hp hl hz => ?_⟩
  have hR : R ≤ (n : ℝ) := by
    have hv := Real.exp_le_exp.mpr hl
    rw [Real.exp_log hp] at hv
    exact hv.trans hn.le
  apply Finset.card_le_card
  intro z h
  rw [Finset.mem_Icc]
  have he : |(z : ℝ)| ≤ (n : ℝ) := (hz z h).trans hR
  exact_mod_cast abs_le.mp he

end Cluster

open Cluster

/-- A joint radical estimate for rational marks gives a uniform bound on
clusters of small integers with bounded modular labels. -/
theorem clusterBound (h : MarkedBound) : ClusterBound := by
  classical
  intro B η hη hη'
  obtain ⟨n, hn⟩ := exists_nat_gt (6 / η)
  have hn' : 6 < η * (n : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hη).mp hn
  have hn1 : 1 ≤ (n : ℝ) := by
    by_contra! he
    linarith only [hn', hη', mul_lt_mul_of_pos_left he hη]
  obtain ⟨w, hw⟩ := chooseChart (Fin n) B
  have hhalf : 0 < η / 2 := half_pos hη
  obtain ⟨F, C, hf, hm⟩ := h (marks w B) (two_marks w B) (Fin n) _ hhalf
  obtain ⟨J, hj⟩ := chooseChartPoint w (marks w B) hf
  let T := (n : ℝ) * markCost (marks w B) +
    ((n : ℝ) - 1) * logMass (Finset.range (scale w * B + 1)) + C
  let K := ((1 + η / 2) * (n : ℝ) + 1) * Real.log (scale w : ℝ) + T
  obtain ⟨M, hM⟩ := box_card K
  refine ⟨max J M, fun s c S hs hc hz ha => ?_⟩
  by_cases small : S.card ≤ J
  · exact small.trans (le_max_left _ _)
  obtain ⟨x, hx, hd, hne, havoid⟩ := hj S (lt_of_not_ge small)
  let P := ((∏ p ∈ s, p : ℕ) : ℝ)
  have hP : 0 < P := by
    unfold P
    exact_mod_cast Finset.prod_pos (s := s) (f := fun p => p) (fun _ hp => (hs _ hp).pos)
  have hmass : Real.log P = logMass s := (mass_prod hs).symm
  have hineq := charge_marked (by simpa using hn1) hhalf hw hs hc
    (fun i => hz _ (hx i)) (fun i => ha _ (hx i)) hd havoid (hm _ hne havoid)
  have hpos : 0 < (scale w : ℝ) := by exact_mod_cast scale_pos w
  have hR := Real.rpow_pos_of_pos hP (1 - η)
  rw [Fintype.card_fin, Real.log_mul hpos.ne' hR.ne', Real.log_rpow hP, hmass] at hineq
  have bound : logMass s ≤ K := by
    apply mass_forced hη hn' hn1 (mass_nonneg s)
    unfold T
    linarith only [hineq]
  refine (hM S _ hR ?_ hz).trans (le_max_right _ _)
  rw [Real.log_rpow hP, hmass]
  linarith only [bound, mul_nonneg hη.le (mass_nonneg s)]

end Erdos451

