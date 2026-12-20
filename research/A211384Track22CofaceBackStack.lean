import A211384Track22CofaceShift

/-!
# Combining both odd deletions below the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.back_stack (h : Prior n) (hn : 2*x≤n) (hy : 0<y)
    (hq : 7≤q) (hr : 11≤r) (hl : q<r) (hd : 2*(q*(r*y))<5*x) :
    a (2*(q*y))*a (2*(r*y))≤a (2*x-1)*a (r*y) := by
  have ha := Nat.mul_le_mul_right (r*y) hq
  have hb := Nat.mul_le_mul_right (q*y) hr
  rw [Nat.mul_left_comm r] at hb
  have hv := Nat.mul_le_mul_right y (Nat.le_of_lt hl)
  have hh := Nat.le_mul_of_pos_right q hy
  let i := (2*(r*y)+2)/3
  let j := max (q*y) i
  have hj : 1<j ∧ j≤r*y ∧ q*y≤j ∧ 2*(r*y)≤3*j ∧ 6*j<2*x := by
    unfold j i
    omega
  apply Nat.le_trans (h.face_shift hn (by decide : 0<2) (by decide : 0<3)
    (.inr (by decide)) hj.1 (Nat.mul_le_mul_left _ hj.2.2.1) hj.2.2.2.1 (by omega))
  exact Nat.mul_le_mul_left _ (term_mono hj.2.1)

theorem back_stack_absorb (hx : 0<x)
    (hp : a (3*x)*a (2*x-1)^2<144*K 5 (2*x)*a x)
    (hk : 14*K 5 (2*x)≤a d)
    (hw : 11*a d≤a (3*x)*a (2*x-1)) : False := by
  have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (a (2*x-1)) hw)
    (show a (3*x)*a (2*x-1)*a (2*x-1)<144*K 5 (2*x)*a x by
      rw [Nat.mul_assoc,←Nat.pow_two];exact hp)
  have hc := Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left _ (term_mono (by omega : x≤2*x-1)))
  have := Nat.lt_of_mul_lt_mul_right hc
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.back_stack
#print axioms A211384Rounding.back_stack_absorb
