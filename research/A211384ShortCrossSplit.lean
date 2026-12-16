import A211384ShortCrossTwin

/-!
# The two remaining possibilities at the first steady prime on nine scales
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {m t q : ℕ}

theorem nine_split (g : Grid t 9) (hl : m < 5*t) (hu : 9*t<2*m)
    (he : mult 2 m=2) (hw : 4*a (m-1)≤3*a m) (ha : a (2*m)≤140*a (m/5)) :
    (mult 9 t=80 ∧ mult 2 t=3 ∧ mult 4 t=18 ∧ 40*a t<a m) ∨
    (mult 9 t=120 ∧ 60*a t<a m ∧ 63 ≤ mult 5 t) := by
  have h₀ := grid_eighty t g
  have h₁ := g.dvd (by decide)
  rw [show a 9=20 by decide +kernel] at h₁
  have h₂ := increasing hu
  rw [mult_eq 2 m,he,mult_eq 9 t] at h₂
  rw [mult_eq 2 m,he] at ha
  have h₃ := increasing (show m/5<t by omega)
  have h₄ := Nat.lt_of_mul_lt_mul_right (show mult 9 t*a t<140*a t by omega)
  have h₅ := no_hundred (m:=m) g
  have h₆ : mult 9 t≠100 := fun h => h₅ h hl hu he hw
  rcases (show mult 9 t=80 ∨ mult 9 t=120 by omega) with h|h
  · have h₇ := low_grid_twin g (by omega) hl hu he hw
    have h₈ := raw_double (m:=4*t) (n:=9*t) (by have := g.1;norm_num at *;omega) (by omega)
    rw [mult_eq 4 t,mult_eq 9 t,h,←mul_assoc] at h₈
    have h₉ := Nat.lt_of_mul_lt_mul_right h₈
    rw [h] at h₂
    exact .inl ⟨h,h₇,twin_four g h₇ (by omega),by omega⟩
  rw [h] at h₂
  have h₇ := increasing hl
  have h₈ := Nat.lt_of_mul_lt_mul_right (show 60*a t < mult 5 t*a t by rw [←mult_eq];omega)
  have h₉ := (g.short (by decide : 5≤9)).dvd (by decide)
  rw [show a 5=7 by decide] at h₉
  exact .inr ⟨h,by omega,by omega⟩

end A211384Short
#print axioms A211384Short.nine_split
