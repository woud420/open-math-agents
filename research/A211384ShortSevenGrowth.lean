import A211384ShortDescent
import A211384APThreeGrowth

/-!
# Doubling growth across twelve steady rows
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {t i j : ℕ}

theorem scale_six (g : Grid t 12) (he : ¬Earlier (12*t))
    (hi : 1 ≤ i) (hj : j≤12) (h : 12*i≤5*j) :
    6*mult i t < mult j t := by
  have hl := (show 2^127≤2^128 by decide).trans
    (g.1.trans (Nat.le_mul_of_pos_left t hi))
  have h' := Nat.mul_le_mul_right t h
  rw [mul_assoc,mul_assoc] at h'
  have hx := A211384AP.Three.double_growth hl h' (Nat.mul_le_mul_right t hj) he
  rw [mult_eq i t,mult_eq j t,←mul_assoc] at hx
  exact Nat.lt_of_mul_lt_mul_right hx

theorem seven_two (g : Grid t 12) (he : ¬Earlier (12*t)) (hb : mult 12 t≤200) :
    mult 2 t=3 ∧ mult 4 t≤33 ∧ 21 ≤ mult 5 t := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := scale_six (i:=2) (j:=5) g he (by decide) (by decide) (by decide)
  have h₂ := scale_six (i:=5) (j:=12) g he (by decide) (by decide) (by decide)
  have h₃ := (g.short (by decide : 5≤12)).lt (by decide : 4<5)
  have h₄ := prime_multiple g.2.1 (by omega)
  have h₅ := mult_lower g.2.1.pos 2
  have h₆ := grid_five t (g.short (by decide))
  omega

theorem seven_four (g : Grid t 12) (he : ¬Earlier (12*t)) (hb : mult 12 t≤200) :
    mult 2 t=3 ∧ mult 4 t=18 ∧ mult 12 t=144 := by
  obtain ⟨h₂,h₄,h₅⟩ := seven_two g he hb
  have h₁ := twin_four (g.short (by decide)) h₂ (by omega)
  have h₃ := g.transfer (by decide : 4∣12)
  rw [h₁] at h₃
  have h₆ := g.dvd (by decide)
  rw [show a 12=24 by decide +kernel] at h₆
  have h₇ := scale_six (i:=5) (j:=12) g he (by decide) (by decide) (by decide)
  have : 72∣mult 12 t := Nat.lcm_dvd h₃ h₆
  exact ⟨h₂,h₁,by omega⟩

end A211384Short
#print axioms A211384Short.scale_six
#print axioms A211384Short.seven_two
#print axioms A211384Short.seven_four
