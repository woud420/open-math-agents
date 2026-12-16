import A211384ShortCrossSplit

/-!
# The exact fifth and sixth quotients on the lower branch
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m t : ℕ}

theorem low_exact (g : Grid t 9) (hl : m < 5*t) (hu : 9*t<2*m)
    (hb : mult 9 t=80) (hc : mult 4 t=18)
    (hd : 40*a t<a m) (he : ¬Earlier (2*m)) :
    (mult 3 t=8 ∨ mult 3 t=16) ∧ mult 5 t=42 ∧ mult 6 t=48 ∧
    a m<42*a t := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := (g.short (by decide : 4≤9)).lt (by decide : 3<4)
  have h₂ := (g.short (by decide : 3≤9)).dvd (by decide)
  rw [show a 3=4 by decide] at h₂
  have h₃ := prime_triple (by omega) g.2.1 (by omega) he
  rw [mult_eq 3 t] at h₃
  have h₄ := Nat.le_of_mul_le_mul_right h₃ (pos _ g.2.1.pos)
  have h₅ := g.transfer (by decide : 3∣9)
  rw [hb] at h₅
  have h₆ : mult 3 t=8 ∨ mult 3 t=16 := by
    by_contra! h
    rw [show mult 3 t=12 by omega] at h₅
    omega
  have h₇ := (g.short (by decide : 6≤9)).transfer (by decide : 3∣6)
  have h₈ := (g.short (by decide : 6≤9)).dvd (by decide)
  rw [show a 6=12 by decide] at h₈
  have h₉ := (g.short (by decide : 8≤9)).transfer (by decide : 4∣8)
  rw [hc] at h₉
  have h₁₀ := g.lt (by decide : 8<9)
  have h₁₁ := (g.short (by decide : 8≤9)).lt (by decide : 6<8)
  have h₁₂ := (g.short (by decide : 6≤9)).lt (by decide : 5<6)
  have h₁₃ := (g.short (by decide : 5≤9)).dvd (by decide)
  rw [show a 5=7 by decide] at h₁₃
  have h₁₄ := increasing (show m < 5*t by omega)
  have h₁₅ := Nat.lt_of_mul_lt_mul_right (show 40*a t < mult 5 t*a t by rw [←mult_eq];omega)
  have h₁₆ : mult 5 t=42 ∧ mult 6 t=48 := by
    clear * - h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₅ hb
    rcases h₆ with h|h <;> rw [h] at h₇ <;> omega
  rw [mult_eq 5 t,h₁₆.1] at h₁₄
  exact ⟨h₆,h₁₆.1,h₁₆.2,by omega⟩

end A211384Short
#print axioms A211384Short.low_exact
