import A211384ShortCrossExact

/-!
# The tripling quotient on the upper branch
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m t : ℕ}
private theorem triple_eight_offset {x : ℕ} (g : Grid t 9)
    (h : mult 3 t = 8) (h' : mult 9 t = 120)
    (hx : 3*(t-1)<x) (hy : x<3*t) : mult 3 x = 15 := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := increasing hx
  have h₂ := increasing hy
  have h₃ := increasing (show 9*(t-1)<3*x by omega)
  have h₄ := increasing (show 3*x<9*t by omega)
  have h₅ := OMA.A211384.prime_increment t (by omega) g.2.1
  have h₆ : t-1 ≤ a (t-1) := increasing.id_le _
  rw [mult_eq 3 (t-1),g.2.2 3 (by decide) (by decide),h] at h₁
  rw [mult_eq 3 t,h] at h₂
  rw [mult_eq 9 (t-1),g.2.2 9 (by decide) (by decide),h'] at h₃
  rw [mult_eq 9 t,h'] at h₄
  by_contra! hh
  rcases (show mult 3 x ≤ 14 ∨ 16 ≤ mult 3 x by omega) with hh|hh <;>
    have := Nat.mul_le_mul_right (a x) hh <;> rw [←mult_eq] at this <;> omega


theorem no_eight (g : Grid t 9) (h : mult 3 t=8) (h' : mult 9 t=120) : False := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := increasing (show 3*(t-1)<3*t-2 by omega)
  have h₂ := increasing (show 3*t-2<3*t-1 by omega)
  have h₃ := increasing (show 3*t-1<3*t by omega)
  have h₄ := OMA.A211384.prime_increment t (by omega) g.2.1
  have h₅ := triple_eight_offset g h h' (show 3*(t-1)<3*t-1 by omega) (by omega)
  have h₆ := triple_eight_offset g h h' (show 3*(t-1)<3*t-2 by omega) (by omega)
  have h₇ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 (3*t-1)))
  have h₈ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 (3*t-2)))
  rw [mult_eq 3 (t-1),g.2.2 3 (by decide) (by decide),h] at h₁
  rw [mult_eq 3 t,h] at h₃
  rw [mult_eq 3 (3*t-1),h₅] at h₇
  rw [mult_eq 3 (3*t-2),h₆] at h₈
  omega

theorem high_triple (g : Grid t 9) (hu : 9*t<2*m) (hb : mult 9 t=120)
    (hc : 63 ≤ mult 5 t) (he : ¬Earlier (2*m)) :
    mult 3 t=12 ∨ mult 3 t=24 := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := (g.short (by decide : 3≤9)).dvd (by decide)
  rw [show a 3=4 by decide] at h₁
  have h₂ := prime_triple (by omega) g.2.1 (by omega) he
  rw [mult_eq 3 t] at h₂
  have h₃ := Nat.le_of_mul_le_mul_right h₂ (pos _ g.2.1.pos)
  have h₄ := g.transfer (by decide : 3∣9)
  rw [hb] at h₄
  have h₅ := A211384Global.triple (Nat.mul_pos (by decide : 0<3) g.2.1.pos)
  rw [show 3*(3*t)=9*t by omega,mult_eq 9 t,hb,mult_eq 3 t,←mul_assoc] at h₅
  have h₆ := Nat.le_of_mul_le_mul_right h₅ (pos _ g.2.1.pos)
  have h₇ : mult 3 t ≠ 8 := fun h => no_eight g h hb
  have h₈ := (g.short (by decide : 6≤9)).dvd (by decide)
  rw [show a 6=12 by decide] at h₈
  have h₉ := (g.short (by decide : 6≤9)).transfer (by decide : 3∣6)
  have h₁₀ := (g.short (by decide : 6≤9)).lt (by decide : 5<6)
  have h₁₁ := g.lt (by decide : 6<9)
  by_contra! h
  rcases (show mult 3 t=16 ∨ mult 3 t=20 ∨ mult 3 t=28 by omega) with h|h|h <;>
    rw [h] at h₄ h₉ <;> omega


theorem high_small_double (g : Grid t 9) (hb : mult 9 t=120) : mult 2 t = 3 ∨ mult 2 t=6 ∨
    mult 2 t=9 := by
  have h₀ := (show 200≤2^128 by decide).trans g.1
  have h₁ := prime_multiple g.2.1 (by omega)
  have h₂ := mult_lower g.2.1.pos 2
  have h₃ := global_small grid_four (by decide) (by decide) (by omega : 200 ≤ 2*t)
    (by decide) (by omega : 19*4*(2*t) ≤ 17*(9*t))
  rw [mult_eq 2 t,mult_eq 9 t,hb,←mul_assoc] at h₃
  have := Nat.lt_of_mul_lt_mul_right h₃
  omega

end A211384Short
#print axioms A211384Short.high_triple
#print axioms A211384Short.high_small_double
