import A211384Track22JointProject
import A211384Track22FiniteCofaceBackTwo

/-!
# A bound at three halves of the base from a projected peak
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.back_ramp (h : Peak 5 5 (2*x)) (hx : 14≤x)
    (he : a (5*(2*x))=modulus (5*(2*x)))
    (hc : a (2*x-1)^3<36*a (2*x))
    (hl : a (5*x)≤4*a d) (hd : d≤5*x) :
    a (3*x)*a (2*x-1)^2<144*K 5 (2*x)*a x := by
  let t := (5*x+2)/3
  have ht := h.before.face_shift (i:=d) (j:=6*x) (by omega : 25*x+1≤5*5*(2*x))
    (by decide : 0<3) (by decide : 0<4) (.inl (by decide)) (by unfold t;omega : 1<t)
    (by unfold t;omega) (by unfold t;omega) (by unfold t;omega)
  have hq := Nat.mul_le_mul_right (a (5*x)) (h.joint_project (by decide) (.inl (by decide)) (by omega))
  rw [quot,show 5*(5*x)=25*x by omega,show Q 5 (2*x)=K 5 (2*x) by rw [K,←he];rfl] at hq
  have hv : a (6*x)≤4*K 5 (2*x)*a (2*x-1) := by
    apply Nat.le_of_mul_le_mul_left _ (positive (show 0<d by
      have := positive (by omega : 0<5*x)
      by_contra! h
      rw [show d=0 by omega,show a 0=0 by decide] at hl
      omega))
    rw [Nat.add_sub_cancel] at ht
    apply Nat.le_trans ht
    apply Nat.le_trans (Nat.mul_le_mul
      (Nat.le_trans hq (Nat.mul_le_mul_left _ hl)) (term_mono (by unfold t;omega : t≤2*x-1)))
    exact le_of_eq (by ac_rfl)
  have ha := h.before.product (by decide : 0<3) (by decide : 0<2) (by omega : 1<x)
    (.inl (by decide)) (by omega)
  rw [show 3*(2*x)=6*x by omega] at ha
  have hh := Nat.mul_le_mul_right (a (2*x-1)^2) (Nat.le_trans ha (Nat.mul_le_mul_right _ hv))
  rw [Nat.mul_right_comm (a (3*x)),Nat.mul_right_comm _ (a x),
    Nat.mul_assoc (4*K ..),←Nat.pow_succ'] at hh
  apply Nat.lt_of_mul_lt_mul_right (a:=a (2*x))
  apply Nat.lt_of_le_of_lt hh
  have hk : 0<K 5 (2*x) := by rw [K,←he];exact q_pos (by decide) (by omega)
  exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left hc (Nat.mul_pos (by decide : 0<4) hk))
    (positive (by omega : 0<x))) (by rw [show 144=4*36 by decide];ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Peak.back_ramp
