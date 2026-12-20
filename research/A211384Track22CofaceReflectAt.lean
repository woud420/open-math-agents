import A211384Track22CofaceReflectProper

/-!
# Reflecting a projected peak across any sufficiently small deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.reflect_at (h : Peak p q (r*x)) (hr : 1<r) (hx : 0<x)
    (ho : p≠2 ∨ ¬2∣r)
    (hu : 0<u) (hv : 0<v) (he : ¬2∣u ∨ ¬2∣v) (ht : 1<t)
    (ha : d≤u*t) (hb : p*(r*x)≤v*t) (hw : u*(v*t)≤p*(q*x)) :
    a d*a (r*x)≤a (q*x)*a t := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hn := Nat.mul_lt_mul_of_pos_left (lt_index hr hx) (Nat.mul_pos hp hq)
  rw [Nat.mul_assoc p q x] at hn
  have hy := h.before.face_shift (Nat.succ_le_of_lt hn) hu hv he ht ha hb
    (Nat.lt_succ_of_le hw)
  have hq' := Nat.mul_le_mul_right (a (q*x)) (h.joint_project hr ho hx)
  rw [quot p (q*x)] at hq'
  rw [Nat.succ_sub_one,←quot p (r*x),Nat.mul_left_comm] at hy
  apply Nat.le_of_mul_le_mul_left _ (q_pos hp (Nat.mul_pos (by omega : 0<r) hx))
  rw [←Nat.mul_assoc (Q ..) (a (q*x))]
  exact Nat.le_trans hy (Nat.mul_le_mul hq' (Nat.le_refl _))

theorem Peak.reflect_tall (h : Peak p q (r*x)) (hr : 1<r) (hx : 0<x)
    (ho : p≠2 ∨ ¬2∣r) (hz : 20≤r*x) (hq : 3*r≤q) :
    a (r*x)^2≤a (q*x)*a ((r*x+1)/2) := by
  let t := (r*x+1)/2
  have hp := h.pair.left.large
  have hh : 20*(2*t)≤21*(r*x) := by unfold t;omega
  have hc := Nat.mul_le_mul (show 2*(2*p+1)≤5*p by omega) hh
  have hv := Nat.mul_le_mul_left p (Nat.mul_le_mul_right x hq)
  rw [Nat.mul_assoc 3,Nat.mul_left_comm p 3] at hv
  rw [Nat.mul_mul_mul_comm,Nat.mul_mul_mul_comm 5,Nat.mul_left_comm (2*p+1) 2] at hc
  rw [Nat.pow_two]
  apply h.reflect_at hr hx ho (by decide : 0<2) (by omega : 0<2*p+1) (.inr (by omega))
    (by unfold t;omega : 1<t) (by unfold t;omega) _ _
  · have ha := Nat.mul_le_mul_left p (show r*x≤2*t by unfold t;omega)
    rw [Nat.mul_left_comm p 2] at ha
    rw [Nat.succ_mul (2*p),Nat.mul_assoc]
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_at
#print axioms A211384Rounding.Peak.reflect_tall
