import A211384ShortHighThree

/-!
# Excluding nine as the doubling quotient on the high branch
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m t : ℕ}

theorem high_double (g : Grid t 9) (hb : mult 9 t=120)
    (hl : m < 5*t) (hu : 9*t<2*m) (_he : mult 2 m=2)
    (hw : 4*a (m-1)≤3*a m) : mult 2 t=3 ∨ mult 2 t=6 := by
  rcases high_small_double g hb with h|h|h
  · exact .inl h
  · exact .inr h
  exfalso
  have h₂ : 9 ≤ mult 2 t := h.ge
  have h' : mult 9 t ≤ 120 := hb.le
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := Nat.mul_le_mul_right (a t) h'
  have h₃ := Nat.mul_le_mul_right (a t) h₂
  rw [←mult_eq] at h₁ h₃
  have h₄ := increasing (show t<2*t by omega)
  have h₅ : 2^128 ≤ 2*t := by have := g.1;omega
  obtain ⟨u,hp,hlow,ht,hs⟩ := A211384Tenth.sample (m:=2*t) (n:=9*t) (d:=4)
    (H:=120) (by decide) (by decide) ((by decide : 2^127 ≤ 2^128).trans h₅)
    (by omega) (by omega)
  have gu : Grid u 4 := ⟨h₅.trans hlow.le,hp,hs⟩
  have ha := increasing hlow
  have hb := increasing ht
  have hc := gu.dvd (by decide)
  rw [show a 4=6 by decide] at hc
  have hd := grid_four u gu
  have he' := Nat.lt_of_mul_lt_mul_right (show mult 4 u*a u<18*a u by rw [←mult_eq];omega)
  have hf : mult 4 u = 12 := by omega
  have hg := (gu.short (by decide : 3≤4)).dvd (by decide)
  rw [show a 3=4 by decide] at hg
  have hh := gu.lt (by decide : 3<4)
  have hi := (gu.short (by decide : 3≤4)).lt (by decide : 2<3)
  have hj := prime_multiple hp (by omega)
  have hk := mult_lower hp.pos 2
  have hm : mult 2 u ≠ 3 :=
    fun h' => fourth_middle (by omega) hp h' (hs 2 (by decide) (by decide)) (.inr hf)
      (hs 4 (by decide) le_rfl)
  have h₂u : mult 2 u=6 := by omega
  have h₃u : mult 3 u=8 := by omega
  have h₅u := increasing.monotone (show 2*u ≤ m-1 by omega)
  have h₆u := increasing (show m<3*u by omega)
  rw [mult_eq 2 u,h₂u] at h₅u
  rw [mult_eq 3 u,h₃u] at h₆u
  omega

end A211384Short
#print axioms A211384Short.high_double
