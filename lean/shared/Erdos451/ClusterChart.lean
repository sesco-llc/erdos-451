module

public import Erdos451.ClusterGrid
public import Erdos451.ClusterMass

@[expose] public section

/-!
# Integer coordinates for the choice of marks

Use the chart directly on an unreduced tuple. A prime in the denominator
either lies in a fixed finite set or divides every coordinate of the tuple.
In the latter case all the coordinate heights decrease.
-/

noncomputable section

namespace Erdos451.Cluster

variable {ι : Type} [Fintype ι]

def scale (w : ι → ℤ) : ℕ := 1 + ∑ i, (w i).natAbs

theorem scale_pos (w : ι → ℤ) : 0 < scale w := by
  unfold scale
  omega

theorem abs_chart_le (w : ι → ℤ) (x : Option ι → ℤ) {R : ℝ}
    (hx : ∀ i, |(x i : ℝ)| ≤ R) :
    |(chart w x : ℝ)| ≤ (scale w : ℝ) * R := by
  rw [chart, Int.cast_add, Int.cast_sum, scale, Nat.cast_add, Nat.cast_one,
    Nat.cast_sum, add_mul, one_mul, Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add (hx none) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [Int.cast_mul, abs_mul, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left (hx _) (Nat.cast_nonneg _)

theorem chart_congr (w : ι → ℤ) {x h : Option ι → ℤ} {p c : ℤ}
    (he : ∀ i, x i ≡ c * h i [ZMOD p]) :
    chart w x ≡ c * chart w h [ZMOD p] := by
  have hsum (S : Finset ι) :
      ∑ i ∈ S, w i * x (some i) ≡ c * ∑ i ∈ S, w i * h (some i) [ZMOD p] := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add]
      exact (show w i * x (some i) ≡ c * (w i * h (some i)) [ZMOD p] by
        rw [mul_left_comm c]; exact (he _).mul_left _).add ih
  rw [chart, chart, mul_add]
  exact (he none).add (hsum _)

private theorem dvd_times {p : ℕ} {a b : ℤ} (hp : p.Prime)
    (h : (p : ℤ) ∣ a * b) : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, hp.dvd_mul] using h

def marks [DecidableEq ι] (w : ι → ℤ) (B : ℕ) : Finset ℚ :=
  {0, 1} ∪ (labels B).biUnion (fun h => Finset.univ.image (point w h))

theorem two_marks [DecidableEq ι] (w : ι → ℤ) (B : ℕ) : 2 ≤ (marks w B).card :=
  (show 2 ≤ ({0, 1} : Finset ℚ).card by simp).trans
    (Finset.card_le_card Finset.subset_union_left)

theorem point_eq (w : ι → ℤ) (x : Option ι → ℤ) (i : ι) :
    point w x i = Rat.divInt (x (some i)) (chart w x) := by
  rw [point, Rat.divInt_eq_div]

theorem den_subset (w : ι → ℤ) (x : Option ι → ℤ)
    (hx : chart w x ≠ 0) (i : ι) :
    (point w x i).den.primeFactors ⊆ (chart w x).natAbs.primeFactors := by
  apply Nat.primeFactors_mono _ (Int.natAbs_pos.mpr hx).ne'
  rw [point_eq, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  exact Rat.den_dvd _ _

private theorem mark_of_cross {p : ℕ} {a q : ℚ} (hp : p.Prime) (hne : q ≠ a)
    (h : (p : ℤ) ∣ q.num * (a.den : ℤ) - a.num * (q.den : ℤ)) :
    p ∈ markFactors a q := by
  apply hp.mem_primeFactors
  · rwa [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  apply (Int.natAbs_pos.mpr _).ne'
  intro he
  apply hne
  have hi := (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr (Rat.den_nz q))
    (Int.natCast_ne_zero.mpr (Rat.den_nz a))).mpr (sub_eq_zero.mp he)
  simpa only [Rat.num_divInt_den] using hi

theorem hits [DecidableEq ι] (w : ι → ℤ) {x h : Option ι → ℤ} {p c B : ℕ}
    (hp : p.Prime) (hh : h ∈ labels B)
    (he : ∀ i, x i ≡ (c : ℤ) * h i [ZMOD (p : ℤ)])
    (hd : ¬ (p : ℤ) ∣ chart w x)
    (i : ι) (ha : point w x i ∉ marks w B) :
    p ∈ finitePrimes (marks w B) (point w x i) := by
  have hd' := chart_congr w he
  have h0 : ¬ (p : ℤ) ∣ chart w h := by
    intro h'
    apply hd
    exact Int.modEq_zero_iff_dvd.mp
      (hd'.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h' _)))
  have hx : chart w x ≠ 0 := fun hf => hd (hf.symm ▸ dvd_zero _)
  have hh' : chart w h ≠ 0 := fun hf => h0 (hf.symm ▸ dvd_zero _)
  have hm : point w h i ∈ marks w B := Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
  refine Finset.mem_biUnion.mpr ⟨_, hm, mark_of_cross hp (fun h' => ha (h' ▸ hm)) ?_⟩
  obtain ⟨t, htx, htd⟩ := Rat.num_den_mk hx (point_eq w x i)
  obtain ⟨u, huh, hud⟩ := Rat.num_den_mk hh' (point_eq w h i)
  have hcross : (p : ℤ) ∣ x (some i) * chart w h - h (some i) * chart w x := by
    apply Int.modEq_zero_iff_dvd.mp
    have h' := ((he (some i)).mul_right (chart w h)).sub (hd'.mul_left (h (some i)))
    rwa [show (c : ℤ) * h (some i) * chart w h - h (some i) *
      ((c : ℤ) * chart w h) = 0 by ring] at h'
  rw [htx, htd, huh, hud,
    show t * (point w x i).num * (u * (point w h i).den) -
      u * (point w h i).num * (t * (point w x i).den) =
        (t*u) * ((point w x i).num * (point w h i).den -
          (point w h i).num * (point w x i).den) by ring] at hcross
  refine (dvd_times hp hcross).resolve_left ?_
  intro h'
  rcases dvd_times hp h' with ht | hu
  · exact hd (htd.symm ▸ dvd_mul_of_dvd_left ht _)
  · exact h0 (hud.symm ▸ dvd_mul_of_dvd_left hu _)

theorem divides_all [DecidableEq ι] (w : ι → ℤ) {x h : Option ι → ℤ} {p c B : ℕ}
    (hw : ∀ h : Option ι → ℤ, h ∈ labels B → chart w h = 0 → h = 0)
    (hp : p.Prime) (hc : ¬ p ∣ c) (hb : scale w * B < p) (hh : h ∈ labels B)
    (he : ∀ i, x i ≡ (c : ℤ) * h i [ZMOD (p : ℤ)])
    (hd : (p : ℤ) ∣ chart w x) (i : Option ι) :
    (p : ℤ) ∣ x i := by
  have he' := (chart_congr w he).symm.trans (Int.modEq_zero_iff_dvd.mpr hd)
  have hpd := (dvd_times hp (Int.modEq_zero_iff_dvd.mp he')).resolve_left
    (fun hpc => hc (Int.natCast_dvd_natCast.mp hpc))
  have hh' : chart w h = 0 := by
    have hle : (chart w h).natAbs ≤ scale w * B := by
      have h0 := abs_chart_le w h (R := (B : ℝ)) (fun j => by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        exact_mod_cast mem_labels.mp hh j)
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h0
      exact_mod_cast h0
    by_contra hne
    have hp' : p ∣ (chart w h).natAbs := by
      rwa [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    exact hb.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hp').trans hle)
  apply Int.modEq_zero_iff_dvd.mp
  simpa only [hw h hh hh', Pi.zero_apply, mul_zero] using he i

private theorem cast_abs (m : ℤ) : (m.natAbs : ℝ) = |(m : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

theorem height_with_mass {x d : ℤ} {q : ℚ} {R : ℝ}
    (hd : d ≠ 0) (he : q = Rat.divInt x d)
    (hR : |(x : ℝ)| ≤ R) (hD : |(d : ℝ)| ≤ R)
    (b : Finset ℕ) (hb : ∀ p ∈ b, p.Prime ∧ (p : ℤ) ∣ x ∧ (p : ℤ) ∣ d) :
    qHeight q + logMass b ≤ Real.log R := by
  obtain ⟨t, htx, htd⟩ := Rat.num_den_mk hd he
  have ht : t ≠ 0 := by
    rintro rfl
    simp [htd] at hd
  have sub : b ⊆ t.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hprime, hx, hd'⟩ := hb p hp
    refine hprime.mem_primeFactors ?_ (Int.natAbs_pos.mpr ht).ne'
    have hx' : p ∣ x.natAbs := by rwa [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    have hd'' : p ∣ d.natAbs := by rwa [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    have hi := Nat.dvd_gcd hx' hd''
    rwa [htx, htd, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left,
      q.reduced.gcd_eq_one, mul_one] at hi
  refine (add_le_add le_rfl ((mass_mono sub).trans (mass_factors _))).trans ?_
  have ht' : 0 < (t.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ht
  have hq : 0 < ((max q.num.natAbs q.den : ℕ) : ℝ) := by
    exact_mod_cast q.den_pos.trans_le (le_max_right _ _)
  rw [qHeight, add_comm, ← Real.log_mul ht'.ne' hq.ne']
  apply Real.log_le_log (mul_pos ht' hq)
  rw [← Nat.cast_mul]
  rcases le_total q.num.natAbs q.den with hl | hl
  · rw [max_eq_right hl, ← Int.natAbs_natCast q.den, ← Int.natAbs_mul, ← htd, cast_abs]
    exact hD
  · rw [max_eq_left hl, ← Int.natAbs_mul, ← htx, cast_abs]
    exact hR

end Erdos451.Cluster

