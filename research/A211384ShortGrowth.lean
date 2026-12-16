import A211384ShortSample
import A211384DilationGridStrong

/-!
# Growth from quotients on the shorter prime interval
-/

namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
set_option maxHeartbeats 3000000

variable {n m d H : ℕ}

theorem grid_bound (hx : ∀ t, Grid t d → H ≤ mult d t)
    (hH : d*H≤100000) (hd : 1≤d) (hm : 2^128 ≤ m)
    (hb : 19*d*m ≤ 17*n) : H*a m < a n := by
  by_contra! h
  obtain ⟨t,hp,hl,ht,hs⟩ := sample hH hd ((by decide : 2^127 ≤ 2^128).trans hm) hb h
  have h₁ := Nat.mul_le_mul_right (a t) (hx t ⟨hm.trans hl.le,hp,hs⟩)
  rw [←mult_eq] at h₁
  exact h.not_gt (((Nat.mul_le_mul_left H (increasing.monotone hl.le)).trans h₁).trans_lt
    (increasing ht))

theorem global_small (hx : ∀ t, Grid t d → H ≤ mult d t)
    (hH : d*H≤100000) (hd : 4≤d) (hm : 200 ≤ m)
    (hs : H ≤ 42 ∨ 8 ≤ d ∧ H ≤ 86 ∨ 15 ≤ d ∧ H ≤ 172 ∨ 17 ≤ d ∧ H ≤ 516)
    (hb : 19*d*m ≤ 17*n) : H*a m < a n := by
  by_cases h : 2^128 ≤ m
  · exact grid_bound hx hH (by omega) h hb
  have h₀ := forty_three hm (by omega)
  rw [mul_assoc 19] at hb
  rcases hs with h₁|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have h₂ := Nat.mul_le_mul_right (a m) h₁
    have h₃ := Nat.mul_le_mul_right m hd
    have := increasing (show 4*m<n by omega)
    omega
  · have h₃ := Nat.mul_le_mul_right m h₁
    have h₄ := increasing (show 2*(4*m)<n by omega)
    have h₅ := double_le (show 0<4*m by omega)
    have := Nat.mul_le_mul_right (a m) h₂
    omega
  · have h₃ := Nat.mul_le_mul_right m h₁
    have h₄ := increasing (show 3*(4*m)<n by omega)
    have h₅ := A211384Global.triple (show 0<4*m by omega)
    have := Nat.mul_le_mul_right (a m) h₂
    omega
  have h₃ := Nat.mul_le_mul_right m h₁
  have h₄ := global_stable grid_four (by decide) (by decide) (by omega : 200 ≤ 4*m)
    (by decide) (by omega : 47*4*(4*m)≤40*n)
  have := Nat.mul_le_mul_right (a m) h₂
  omega

theorem raw_double (hm : 2^127 ≤ m) (hb : 38*m ≤ 17*n) :
    3*a m < a n := by
  obtain ⟨f,hf⟩ := many hm
  obtain ⟨hp,h₀,h₁⟩ := hf 0
  have h₂ := prime_multiple hp (by norm_num at hm;omega)
  have h₃ := mult_lower hp.pos 2
  have h₄ := Nat.mul_le_mul_right (a (f 0)) (show 3 ≤ mult 2 (f 0) by omega)
  rw [←mult_eq] at h₄
  have := increasing h₀
  have := increasing (show 2*f 0<n by omega)
  omega

theorem grid_nine (t : ℕ) (g : Grid t 9) : 60 ≤ mult 9 t := by
  have h₀ := (show 200≤2^128 by decide).trans g.1
  have h₁ := g.dvd (by decide)
  rw [show a 9=20 by decide +kernel] at h₁
  have h₂ := (g.short (by decide : 4≤9)).dvd (by decide)
  rw [show a 4=6 by decide] at h₂
  have h₃ := prime_multiple g.2.1 (by omega)
  have h₄ := mult_lower g.2.1.pos 2
  have h₅ : 40*a t < a (9*t) := by
    by_cases h : mult 2 t=3
    · have h₆ := grid_four _ (g.short (by decide))
      have h₇ := fourth_middle (by omega) g.2.1 h (g.2.2 2 (by decide) (by decide))
      have h₈ : mult 4 t ≠ 12 := fun hh => h₇ (.inr hh) (g.2.2 4 (by decide) (by decide))
      have h₉ := Nat.mul_le_mul_right (a t) (show 18 ≤ mult 4 t by omega)
      rw [←mult_eq] at h₉
      have := g.1
      have := raw_double (by norm_num at *;omega : 2^127 ≤ 4*t) (by omega : 38*(4*t) ≤ 17*(9*t))
      omega
    have h₆ := Nat.mul_le_mul_right (a t) (show 6 ≤ mult 2 t by omega)
    rw [←mult_eq] at h₆
    have := global_small grid_four (by decide) (by decide) (by omega : 200 ≤ 2*t)
      (by decide) (by omega : 19*4*(2*t) ≤ 17*(9*t))
    omega
  rw [mult_eq 9 t] at h₅
  have := Nat.lt_of_mul_lt_mul_right h₅
  omega

theorem global_nine (hm : 200 ≤ m) (hb : 171*m ≤ 17*n) :
    60*a m < a n :=
  global_small grid_nine (by decide) (by decide) hm (by decide) hb

end A211384Short
#print axioms A211384Short.grid_bound
#print axioms A211384Short.global_small
#print axioms A211384Short.raw_double
#print axioms A211384Short.grid_nine
#print axioms A211384Short.global_nine
