import A211384ShortSevenGrowth

/-!
# The ninth quotient when the twelfth is at most two hundred
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {t : ℕ}

theorem seven_nine (g : Grid t 12) (he : ¬Earlier (12*t)) (hb : mult 12 t≤200) :
    mult 2 t=3 ∧ mult 4 t=18 ∧ mult 12 t=144 ∧
      ((mult 9 t=80 ∧ (mult 3 t=8 ∨ mult 3 t=16)) ∨ (mult 9 t=120 ∧ mult 3 t=12)) := by
  obtain ⟨h₂,h₄,h₁₂⟩ := seven_four g he hb
  have h₁ := scale_six (i:=5) (j:=12) g he (by decide) (by decide) (by decide)
  have h₅ := (g.short (by decide : 5≤12)).dvd (by decide)
  have h₁₀ := (g.short (by decide : 10≤12)).transfer (by decide : 5∣10)
  have h₁₁ := g.lt (by decide : 10<12)
  have h₉ := (g.short (by decide : 10≤12)).lt (by decide : 9<10)
  have h₆ := grid_five t (g.short (by decide))
  rw [show a 5=7 by decide] at h₅
  rw [show mult 5 t=21 by omega] at h₁₀
  have hg := g.short (by decide : 9≤12)
  have hl := grid_eighty t hg
  have hv := hg.dvd (by decide)
  rw [show a 9=20 by decide +kernel] at hv
  have hx := hg.transfer (by decide : 3∣9)
  have h₃ := (g.short (by decide : 3≤12)).dvd (by decide)
  rw [show a 3=4 by decide] at h₃
  have hu := (g.short (by decide : 4≤12)).lt (by decide : 3<4)
  have hp := scale_six (i:=1) (j:=3) g he (by decide) (by decide) (by decide)
  have := mult_lower g.2.1.pos 1
  have hw := Nat.mul_le_mul_left 6 this
  have hz : ¬ (mult 3 t=8 ∧ mult 9 t=120) := fun h => no_eight hg h.1 h.2
  refine ⟨h₂,h₄,h₁₂,?_⟩
  rcases (show mult 3 t=8 ∨ mult 3 t=12 ∨ mult 3 t=16 by omega)
    with h|h|h <;> rw [h] at hx <;> omega

end A211384Short
#print axioms A211384Short.seven_nine
