import A211384DilationRectangle

/-!
# A low product entails large overlaps with an entire terminal interval
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000

variable {x y i t P : ℕ}

theorem LightPair.past (h : LightPair x y) (ho : y≤x) (ht : i < y)
    (hg : 1 < incrementAt y) :
    mult i x+(y-i)+1 ≤ mult y x := by
  have hx := h.left
  have hy := h.right
  have h₀ : 0<x := by omega
  have h₁ := gap_upper (show 0<x-1 by omega) (by omega)
    (show x*y≤x*y by omega) h.small
  have h₂ : 0<mult y x*incrementAt x := Nat.mul_pos
    ((show 0<y by omega).trans_le (mult_lower h₀ _)) (incrementAt_pos h₀)
  have h₃ : mult y (x-1)<mult y x := by
    apply gap_step (by omega) (by omega)
    rw [←mul_assoc] at h₁
    exact (show mult y x*incrementAt x < mult y x*incrementAt x*incrementAt y by
      simpa using Nat.mul_lt_mul_of_pos_left hg h₂).trans_le h₁
  have h₄ := predecessor_order hy ho
  have h₅ : mult i x+(y-1-i) ≤ mult (y-1) x := by
    suffices ∀ j, mult i x+j ≤ mult (i+j) x from by
      simpa only [show i+(y-1-i)=y-1 by omega] using this (y-1-i)
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [←add_assoc,←add_assoc]
      exact Nat.lt_of_le_of_lt ih (mult_increasing h₀ (Nat.lt_succ_self (i+j)))
  omega

theorem LightPair.past_gcd (h : LightPair x y) (ho : y≤x) (hi : 1 ≤ i) (ht : i < y)
    (hg : 1 < incrementAt y)
    (hl : a y ≤ a i+(y-i)*(incrementAt x*incrementAt y)) :
    incrementAt x*incrementAt y < (a x).gcd (a i) ∧
    incrementAt x*incrementAt y < (a (x-1)).gcd (a i) := by
  have hx := h.left
  have h₀ : 0<x := by omega
  let P := incrementAt x*incrementAt y
  have h₁ := gap_upper (show 0<x-1 by omega) (by omega)
    (show x*y≤x*y by omega) h.small
  have h₂ := (Nat.mul_le_mul_right P (h.past ho ht hg)).trans (h₁.trans hl)
  rw [add_mul,add_mul,one_mul] at h₂
  have hp : 1<P := h.jump
  have h₃ : mult i x*P<a i := by unfold P at *;omega
  have h₄ : P*a (x*i)<a x*a i := by
    rw [mul_comm x,mult_eq i x,←mul_assoc,mul_comm P,mul_comm (a x)]
    exact Nat.mul_lt_mul_of_pos_right h₃ (pos _ h₀)
  have h₅ : incrementAt x<P := by
    simpa [P] using Nat.mul_lt_mul_of_pos_left hg (incrementAt_pos h₀)
  have h₆ := (rectangle_move hx hi h₄.le h₅.le).2 h₅
  exact ⟨(gcd_of_rectangle h₀ hi).2 h₄,(gcd_of_rectangle (by omega) hi).2 h₆⟩

end A211384Global
#print axioms A211384Global.LightPair.past_gcd
