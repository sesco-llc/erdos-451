module

public import Rates451.WeightedProjection
public import Rates451.Harmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The complete arithmetic cost at a given scale
-/

@[expose] public section
namespace Erdos451.Rates.Ceiling

variable {m s B M : ℕ}

noncomputable def bill (m B s : ℕ) := Price.threshold m s + Price.listSize m B s

set_option exponentiation.threshold 512 in
lemma price_cap (hr : 40000*m ≤ s) (hs : 1 ≤ s) :
    Twin (Price.threshold m s) (30000*s^300) := by
  have he := (degree_cap hr hs).power (Bit.nat (by decide : 1000 ≤ 2^10))
  have hu := ((Bit.refl 2).mul ((Bit.refl s).pow 3)).mul (unit_cap hr)
  have hc := ((digit_cap s).add he).add hu.asTwin
  have h₀ : s ≤ s^2 := Nat.le_self_pow (by decide) _
  have h₁ : s^2 ≤ s^300 := Nat.pow_le_pow_right hs (by decide)
  exact ((Bit.refl 2).asTwin.mul hc).up (by omega)

lemma list_cap (hr : 40000*m ≤ s) (hs : 1 ≤ s) (hb : 2*B+1 ≤ s) :
    Twin (Price.listSize m B s) (40*s^2) := by
  have h₀ : s ≤ s^2 := Nat.le_self_pow (by decide) _
  have hu := ((Bit.refl s).trans hr).pow 2
  have hv := ((Bit.refl s).trans hb).pow 2
  exact ((degree_cap hr hs).add (hu.mul hv).asTwin).up (by omega)

lemma bill_cap (m B : ℕ) :
    Twin (bill m B (Harmonic.width m B)^2) (32768*(Harmonic.width m B)^300) := by
  obtain ⟨hp,h₀,h₁⟩ := Harmonic.lower m B
  have hs : 1 ≤ Harmonic.width m B := by omega
  have hr := Harmonic.card_bound h₀
  have hc := (price_cap hr hs).add (list_cap hr hs h₁)
  have hu := Nat.pow_le_pow_right hs (by decide : 2 ≤ 300)
  have hv := Nat.le_self_pow (by decide : 300 ≠ 0) (Harmonic.width m B)
  exact (hc.power (Bit.nat (by decide : 2 ≤ 2^1))).up (by omega)

lemma width_bound (hm : 1 ≤ M) :
    Bit (Harmonic.width (2*M) (1048576*M^9)) (321000*M) := by
  have hg := ((Bit.nat (by decide : 2 ≤ 2^1)).mul
    ((Bit.nat (by decide : 1048576 ≤ 2^20)).mul ((Bit.refl M).pow 9))).succ.log
  unfold Harmonic.width
  exact ((Bit.nat (by decide : 3 ≤ 2^2)).pow _).succ.up (by unfold Harmonic.power; omega)

def index (M : ℕ) := 97000000*M

def threshold (M : ℕ) := binary (binary (binary (index M)))

theorem arithmetic (hm : 1 ≤ M) :
    bill (2*M) (1048576*M^9) (Harmonic.width (2*M) (1048576*M^9)) ^ 2 ≤ threshold M := by
  have h := bill_cap (2*M) (1048576*M^9)
  have hu := (Bit.nat (by decide : 32768 ≤ 2^15)).mul ((width_bound hm).pow 300)
  apply h.up (b:=binary (index M))
  exact hu.up (by unfold index; omega)

end Erdos451.Rates.Ceiling
