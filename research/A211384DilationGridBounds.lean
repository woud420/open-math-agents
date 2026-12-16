import A211384DilationGrid47

/-!
# Uniform lower bounds at intermediate dilations
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m n t d H : ℕ}

theorem global_stable (hx : ∀ t, Grid t d → H ≤ mult d t)
    (hH : d*H≤100000) (hd : 4≤d) (hm : 200 ≤ m)
    (hs : H ≤ 42 ∨ 10 ≤ d ∧ H ≤ 85 ∨ 21 ≤ d ∧ H ≤ 903)
    (hb : 47*d*m ≤ 40*n) : H*a m < a n := by
  by_cases h : 2^128 ≤ m
  · exact Grid.bound hx hH (by omega) h hb
  have h₀ := A211384Edge.forty_three hm (by omega)
  rcases hs with h₁|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have h₂ := Nat.mul_le_mul_right (a m) h₁
    have h₃ := Nat.mul_le_mul_right m hd
    rw [mul_assoc 47] at hb
    have := increasing (show 4*m<n by omega)
    omega
  · have h₃ := Nat.mul_le_mul_right m h₁
    rw [mul_assoc 47] at hb
    have h₄ := increasing (show 2*(4*m)<n by omega)
    have h₅ := Nat.mul_le_mul_right (a (4*m)) (mult_lower (show 0<4*m by omega) 2)
    rw [←mult_eq] at h₅
    have := Nat.mul_le_mul_right (a m) h₂
    omega
  have h₃ := Nat.mul_le_mul_right m h₁
  rw [mul_assoc 47] at hb
  have h₄ := Nat.mul_le_mul_right (a m) h₂
  have h₅ := six_global (by omega : 200 ≤ 4*m)
  have := increasing (show 6*(4*m)<n by omega)
  omega

theorem grid_6 (t : ℕ) (g : Grid t 6) : 24 ≤ mult 6 t := by
  have h₁ := g.lt (by decide : 5<6)
  have h₂ := grid_five t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [show a 6=12 by decide +kernel] at h₃
  omega

theorem grid_7 (t : ℕ) (g : Grid t 7) : 26 ≤ mult 7 t := by
  have h₁ := g.lt (by decide : 6<7)
  have h₂ := grid_6 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [show a 7=13 by decide +kernel] at h₃
  omega

theorem grid_8 (t : ℕ) (g : Grid t 8) : 36 ≤ mult 8 t := by
  have h₁ := g.lt (by decide : 7<8)
  have h₂ := grid_7 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [show a 8=18 by decide +kernel] at h₃
  omega

theorem grid_9 (t : ℕ) (g : Grid t 9) : 40 ≤ mult 9 t := by
  have h₁ := g.lt (by decide : 8<9)
  have h₂ := grid_8 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [show a 9=20 by decide +kernel] at h₃
  omega

theorem grid_10 (t : ℕ) (g : Grid t 10) : 42 ≤ mult 10 t := by
  have h₁ := g.lt (by decide : 9<10)
  have h₂ := grid_9 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [show a 10=21 by decide +kernel] at h₃
  omega

theorem grid_11 (t : ℕ) (g : Grid t 11) : 44 ≤ mult 11 t := by
  have h₁ := g.lt (by decide : 10<11)
  have h₂ := grid_10 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [show a 11=22 by decide +kernel] at h₃
  omega

theorem grid_12 (t : ℕ) (g : Grid t 12) : 48 ≤ mult 12 t := by
  have h₁ := g.lt (by decide : 11<12)
  have h₂ := grid_11 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [show a 12=24 by decide +kernel] at h₃
  omega

theorem grid_13 (t : ℕ) (g : Grid t 13) : 50 ≤ mult 13 t := by
  have h₁ := g.lt (by decide : 12<13)
  have h₂ := grid_12 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [show a 13=25 by decide +kernel] at h₃
  omega

theorem grid_14 (t : ℕ) (g : Grid t 14) : 78 ≤ mult 14 t := by
  have h₁ := g.lt (by decide : 13<14)
  have h₂ := grid_13 t (g.short (by decide))
  have h₃ := g.dvd (by decide)
  rw [show a 14=39 by decide +kernel] at h₃
  omega

end A211384Global
#print axioms A211384Global.global_stable
#print axioms A211384Global.grid_14
