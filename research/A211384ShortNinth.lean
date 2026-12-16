import A211384ShortGrowth

/-!
# The ninth quotient cannot equal sixty on a steady grid
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m n t : ℕ}

private theorem triple_const {x : ℕ} (g : Grid t 9)
    (h : mult 3 t = 12) (h' : mult 9 t = 60)
    (hx : 3*(t-1)<x) (hy : x<3*t) : mult 3 x = 5 := by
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
  rcases (show mult 3 x ≤ 4 ∨ 6 ≤ mult 3 x by omega) with hh|hh <;>
    have := Nat.mul_le_mul_right (a x) hh <;> rw [←mult_eq] at this <;> omega

theorem grid_no_sixty (g : Grid t 9) (h : mult 3 t=12) (h' : mult 9 t=60) : False := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₂ := increasing (show 3*t-1<3*t by omega)
  have h₃ := OMA.A211384.prime_increment t (by omega) g.2.1
  have h₄ := triple_const g h h' (show 3*(t-1)<3*t-1 by omega) (by omega)
  have h₅ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 (3*t-1)))
  obtain ⟨i,hi⟩ := g.2.1.odd_of_ne_two (by omega)
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣3*t-1 by omega))
  rw [mult_eq 3 (t-1),g.2.2 3 (by decide) (by decide),h] at h₁
  rw [mult_eq 3 t,h] at h₂
  rw [mult_eq 3 (3*t-1),h₄] at h₅
  omega

private theorem triple_four {x : ℕ} (g : Grid t 9)
    (h : mult 3 t = 4) (h' : mult 9 t = 60)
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

theorem grid_no_four (g : Grid t 9) (h : mult 3 t=4) (h' : mult 9 t=60) : False := by
  have h₀ := (show 128≤2^128 by decide).trans g.1
  have h₁ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₂ := increasing (show 3*t-1<3*t by omega)
  have h₃ := OMA.A211384.prime_increment t (by omega) g.2.1
  have h₄ := triple_four g h h' (show 3*(t-1)<3*t-1 by omega) (by omega)
  have h₅ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 (3*t-1)))
  obtain ⟨i,hi⟩ := g.2.1.odd_of_ne_two (by omega)
  have h₆ := (show 3∣a 2 by decide).trans (term_dvd (show 2∣3*t-1 by omega))
  rw [mult_eq 3 (t-1),g.2.2 3 (by decide) (by decide),h] at h₁
  rw [mult_eq 3 t,h] at h₂
  rw [mult_eq 3 (3*t-1),h₄] at h₅
  omega

theorem grid_eighty (t : ℕ) (g : Grid t 9) : 80 ≤ mult 9 t := by
  have h₀ := grid_nine t g
  have h₁ := g.dvd (by decide)
  rw [show a 9=20 by decide +kernel] at h₁
  by_contra! h
  have h₂ : mult 9 t=60 := by omega
  have h₃ := g.transfer (by decide : 3∣9)
  rw [h₂] at h₃
  have h₄ := (g.short (by decide : 3≤9)).dvd (by decide)
  rw [show a 3=4 by decide] at h₄
  have h₅ := A211384Global.triple (Nat.mul_pos (by decide : 0<3) g.2.1.pos)
  rw [show 3*(3*t)=9*t by omega,mult_eq 9 t,h₂,mult_eq 3 t,←mul_assoc] at h₅
  have h₆ := Nat.le_of_mul_le_mul_right h₅ (pos _ g.2.1.pos)
  have h₇ := prime_multiple g.2.1 ((show 3≤2^128 by decide).trans g.1)
  have h₈ := mult_lower g.2.1.pos 2
  have h₉ := (g.short (by decide : 3≤9)).lt (by decide : 2<3)
  have h₁₀ : mult 3 t=4 ∨ mult 3 t=12 := by
    rcases (show mult 3 t=4 ∨ mult 3 t=8 ∨ mult 3 t=12 by omega) with h'|h'|h'
    · exact .inl h'
    · rw [h'] at h₃
      omega
    exact .inr h'
  rcases h₁₀ with h'|h'
  · exact grid_no_four g h' h₂
  exact grid_no_sixty g h' h₂

theorem global_eighty (hm : 200 ≤ m) (hb : 171*m ≤ 17*n) :
    80*a m < a n :=
  global_small grid_eighty (by decide) (by decide) hm (by decide) hb

end A211384Short
#print axioms A211384Short.global_eighty
#print axioms A211384Short.grid_no_sixty
#print axioms A211384Short.grid_eighty
