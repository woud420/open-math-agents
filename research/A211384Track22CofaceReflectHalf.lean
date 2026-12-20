import A211384Track22CofaceReflectFactor
import A211384Track22CofaceShift

/-!
# A lower bound for the binary quotient at a nearby even reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.reflect_half (h : Peak 5 5 (2*x)) (hx : 14≤x)
    (hd : 2*d≤5*x) : a d*a (2*x)≤a (5*x)*a (2*x-1) := by
  let t := (5*x+2)/3
  have ht := h.before.face_shift (i:=d) (j:=5*(2*x)) (by omega : 25*x+1≤5*5*(2*x))
    (by decide : 0<2) (by decide : 0<7) (.inr (by decide)) (by unfold t;omega : 1<t)
    (by unfold t;omega) (by unfold t;omega) (by unfold t;omega)
  have hq := Nat.mul_le_mul_right (a (5*x)) (h.joint_project (by decide) (.inl (by decide)) (by omega))
  rw [quot,show 5*(5*x)=25*x by omega] at hq
  rw [Nat.add_sub_cancel,←quot 5 (2*x),Nat.mul_left_comm] at ht
  apply Nat.le_of_mul_le_mul_left _ (q_pos (by decide : 0<5) (by omega : 0<2*x))
  rw [←Nat.mul_assoc (Q ..) (a (5*x))]
  exact Nat.le_trans ht (Nat.mul_le_mul hq (term_mono (by unfold t;omega)))

theorem Peak.reflect_half_pay (h : Peak 5 5 (2*x)) (hx : 14≤x)
    (hd : 2*d≤5*x) (hc : a (2*x-1)^3<36*a (2*x)) (hl : a (5*x)≤4*a (2*d))
    (he : a (2*d)=modulus (2*d)) (hv : 0<d) :
    a (2*x-1)^2<144*K 2 d := by
  have ht := h.reflect_half hx hd
  have hh := Nat.mul_lt_mul_of_pos_left hc (positive hv)
  rw [Nat.mul_left_comm (a d) 36] at hh
  have hw := Nat.lt_of_lt_of_le hh
    (Nat.mul_le_mul_left _ (Nat.le_trans ht (Nat.mul_le_mul_right _ hl)))
  rw [he,←pitch (by decide : 1<2) hv,Nat.pow_succ] at hw
  apply Nat.lt_of_mul_lt_mul_right (a:=a (2*x-1))
  apply Nat.lt_of_mul_lt_mul_left (a:=a d)
  exact Nat.lt_of_lt_of_eq hw (by rw [show 144=36*4 by decide];ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_half
#print axioms A211384Rounding.Peak.reflect_half_pay
