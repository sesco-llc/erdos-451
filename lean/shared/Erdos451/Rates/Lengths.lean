module

public import Erdos451.Rates.Bounds

/-!
# Assigning complementary lengths to a factor and its quotients
-/

@[expose] public section
noncomputable section
namespace Erdos451.Rates.Arithmetic
open OAI.NumberTheory.ABC.Effective Real

variable (P : Params)

def width : ℝ := P.H / P.k

def base : ℕ := ⌊exp (width P)⌋₊ + 1

def target : ℝ := exp (P.H - 2 * width P)

theorem width_pos : 0 < width P := div_pos P.H_pos P.k_pos

theorem base_pos : 0 < base P := Nat.succ_pos _

theorem base_large : exp (width P) < base P := by
  rw [base, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem base_height : (base P : ℝ) ≤ exp (P.H / P.k + 1) := by
  have h1 := Real.add_one_le_exp 1
  have h2 := Real.one_le_exp (width_pos P).le
  have h3 := Nat.floor_le (Real.exp_pos (width P)).le
  rw [base, Nat.cast_add, Nat.cast_one, ← width, exp_add]
  nlinarith only [h1,h2,h3]

lemma base_power {n : ℕ} (hn : 0 < n) :
    exp ((n : ℝ) * width P) < ((base P ^ n : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ (base_large P) (exp_pos _).le (by omega)

theorem all_digits {n : ℕ} (h : (n : ℝ) ≤ target P) : n < base P ^ P.k := by
  have hall : (P.k : ℝ) * width P = P.H := mul_div_cancel₀ _ P.k_pos.ne'
  have hh : (n : ℝ) < ((base P ^ P.k : ℕ) : ℝ) := by
    refine h.trans_lt (lt_trans (exp_lt_exp.mpr ?_) (base_power P (NeZero.pos P.k)))
    linarith only [hall,width_pos P]
  exact_mod_cast hh

theorem split_digits {G : ℕ} (hg : 0 < G) (h : (G : ℝ) ≤ target P) :
    ∃ l : ℕ, 0 < l ∧ l < P.k ∧ G < base P ^ l ∧
      ∀ n : ℕ, ((n * G : ℕ) : ℝ) ≤ target P → n < base P ^ (P.k-l) := by
  have hw := width_pos P
  have hg0 : 0 < (G : ℝ) := by exact_mod_cast hg
  have hall : (P.k : ℝ) * width P = P.H := mul_div_cancel₀ _ P.k_pos.ne'
  let t := log (G : ℝ) / width P
  let l := ⌊t⌋₊ + 1
  have ht : 0 ≤ t := div_nonneg (log_natCast_nonneg _) hw.le
  have hl : 0 < l := Nat.succ_pos _
  have h1 : (l : ℝ) * width P ≤ log (G : ℝ) + width P := by
    have hh := (le_div_iff₀ hw).mp (Nat.floor_le ht)
    rw [show l = ⌊t⌋₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
    linarith
  have h2 := (Real.log_le_iff_le_exp hg0).mpr h
  have h3 : l < P.k := by
    have hx : (l : ℝ) * width P < P.k * width P := by
      linarith only [h1, h2, hw, hall]
    exact_mod_cast (lt_of_mul_lt_mul_right hx hw.le)
  refine ⟨l,hl,h3,?_,?_⟩
  · have h4 : log (G : ℝ) < l * width P := by
      rw [← div_lt_iff₀ hw, show l = ⌊t⌋₊ + 1 from rfl, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hx : (G : ℝ) < ((base P ^ l : ℕ) : ℝ) := by
      simpa only [Real.exp_log hg0] using (exp_lt_exp.mpr h4).trans (base_power P hl)
    exact_mod_cast hx
  · intro n hn
    rw [Nat.cast_mul] at hn
    have hrem : target P ≤ exp (((P.k-l : ℕ) : ℝ) * width P) * G := by
      rw [target, Nat.cast_sub h3.le, ← Real.exp_log hg0, ← exp_add]
      exact exp_le_exp.mpr (by linarith only [h1,hall,hw])
    have hlt := (le_of_mul_le_mul_right (hn.trans hrem) hg0).trans_lt
      (base_power P (Nat.sub_pos_of_lt h3))
    exact_mod_cast hlt

end Erdos451.Rates.Arithmetic
