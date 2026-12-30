module

public import Erdos451.Rates.Local

/-!
# Congruent replacements off a prescribed hypersurface
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Arithmetic
open Finset MvPolynomial

lemma small_grid (x : ℤ) {M D d : ℕ} (hM : 0 < M) (hD : 0 < D)
    (hc : M.Coprime D) :
    ∃ T : Finset ℤ, T.card = d ∧ ∀ y ∈ T,
      x ≡ y [ZMOD (M : ℤ)] ∧ (D : ℤ) ∣ y ∧ y.natAbs ≤ M * D * d := by
  let u := (x % (M : ℤ)).toNat
  have hx : x ≡ (u : ℤ) [ZMOD (M : ℤ)] := by
    unfold u
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hM.ne'))]
    simp [Int.ModEq]
  let v := Nat.chineseRemainder hc u 0
  have hv : v.val < M * D := Nat.chineseRemainder_lt_mul hc _ _ hM.ne' hD.ne'
  have hdv := Nat.modEq_zero_iff_dvd.mp v.property.2
  let f := fun i : ℕ => ((v.val + M*D*i : ℕ) : ℤ)
  have inj : Function.Injective f := by
    intro i j he
    have h : v.val + M*D*i = v.val + M*D*j := Int.ofNat_inj.mp he
    exact Nat.eq_of_mul_eq_mul_left (mul_pos hM hD) (Nat.add_left_cancel h)
  refine ⟨(range d).image f, by rw [card_image_of_injective _ inj, card_range], ?_⟩
  intro y hy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  refine ⟨hx.trans (Int.natCast_modEq_iff.mpr (v.property.1.symm.trans ?_)), ?_, ?_⟩
  · have he := (Nat.modEq_zero_iff_dvd.mpr
      (show M ∣ M * D * i from dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).add_left v.val
    simpa only [add_zero] using he.symm
  · exact Int.natCast_dvd_natCast.mpr
      (dvd_add hdv (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  · rw [show f i = ((v.val + M*D*i : ℕ) : ℤ) from rfl, Int.natAbs_natCast]
    calc
      _ ≤ M * D + M * D * i := Nat.add_le_add_right hv.le _
      _ = M * D * (i+1) := by ring
      _ ≤ M * D * d := Nat.mul_le_mul_left _ (mem_range.mp hi)

variable {β : Type} [Fintype β] {r m : ℕ}

theorem replace_point {ℓ t : ℕ} {G : β → ℕ} (hℓ : ℓ.Prime)
    (w : ∀ b, LocalCore ℓ t (G b)) (x : Fin r → ℤ)
    {F : MvPolynomial (Fin r) ℚ} (hf : F ≠ 0)
    (hd : F.totalDegree + r^2 * (2*m+1)^2 < ℓ^(t+1)) :
    ∃ y : Fin r → ℤ,
      eval (fun i => (y i : ℚ)) F ≠ 0 ∧ Separated m y ∧
      (∀ i, x i ≡ y i [ZMOD (↑(ℓ^(t+1)) : ℤ)]) ∧
      (∀ b i, ((w b).unit : ℤ) ∣ y i) ∧
      ∀ i, (y i).natAbs ≤ (ℓ^(t+1))^(Fintype.card β + 2) := by
  let M := ℓ^(t+1)
  let D := ∏ b, (w b).unit
  have hM : 0 < M := pow_pos hℓ.pos _
  have hD : 0 < D := prod_pos fun b _ => (w b).unit_pos
  have hc : M.Coprime D := by
    apply Nat.Coprime.pow_left
    apply hℓ.coprime_iff_not_dvd.mpr
    exact (Nat.prime_iff.mp hℓ).not_dvd_finsetProd
      (fun b _ => hℓ.coprime_iff_not_dvd.mp (w b).coprime)
  choose T hT he using fun i => small_grid (d := M) (x i) hM hD hc
  obtain ⟨y, hy, hyF, hys⟩ := choose_point hf (S := T) (m := m) fun i => by
    rw [Fintype.card_fin, hT]
    exact hd
  refine ⟨y, hyF, hys, fun i => (he i _ (hy i)).1, ?_, ?_⟩
  · intro b i
    exact dvd_trans (Int.natCast_dvd_natCast.mpr
      (show (w b).unit ∣ D from dvd_prod_of_mem _ (mem_univ b))) (he i _ (hy i)).2.1
  · intro i
    refine (he i _ (hy i)).2.2.trans ?_
    have hu : D ≤ M ^ Fintype.card β := by
      simpa only [card_univ] using prod_le_pow_card univ (fun b => (w b).unit)
        M (fun b _ => (w b).unit_bound)
    calc
      M * D * M ≤ M * (M ^ Fintype.card β) * M := by gcongr
      _ = M^(Fintype.card β + 2) := by rw [pow_add]; ring

end Erdos451.Rates.Arithmetic
