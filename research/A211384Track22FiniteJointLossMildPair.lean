import A211384Track22FiniteJointLossMildStack

/-!
# Charging two deletions at different scales to a third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointMildAt (x i : Nat) := 3*(x/i)
def jointMildRise (p x i : Nat) := jointMildQ p 3 x i*a (jointMildAt x i)

theorem joint_mild_at (hx : 0<x) (hd : i∣x) :
    1<jointMildAt x i ∧ i*jointMildAt x i=3*x := by
  have hi : 0< i := Nat.pos_of_dvd_of_pos hd hx
  have := Nat.div_pos (Nat.le_of_dvd hx hd) hi
  unfold jointMildAt
  rw [Nat.mul_left_comm,Nat.mul_div_cancel' hd]
  omega

theorem joint_mild_at_le (hx : 0<x) (hi : i∣x) (hj : j∣x) (hv : p*j≤m*i) :
    p*jointMildAt x i≤m*jointMildAt x j := by
  have hi' := (joint_mild_at hx hi).2
  have hj' := (joint_mild_at hx hj).2
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos
    (Nat.pos_of_dvd_of_pos hi hx) (Nat.pos_of_dvd_of_pos hj hx))
  calc
    i*j*(p*jointMildAt x i) = p*j*(i*jointMildAt x i) := by ac_rfl
    _ ≤ m*i*(j*jointMildAt x j) := by rw [hi',hj'];exact Nat.mul_le_mul_right _ hv
    _ = _ := by ac_rfl

theorem joint_mild_high (hi : i∣x) (ha : 3*m< i)
    (hb : m≤x/i) (hp : k≤p) :
    m*(p*jointMildAt x i)+k*m≤p*x := by
  have hh := Nat.mul_le_mul_right (x/i) (show 3*m+1≤ i from ha)
  rw [Nat.succ_mul,Nat.mul_div_cancel' hi] at hh
  have hj := Nat.mul_le_mul_left p hh
  rw [Nat.mul_add] at hj
  unfold jointMildAt
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul hp hb) _) hj)

end A211384Rounding
#print axioms A211384Rounding.joint_mild_at
#print axioms A211384Rounding.joint_mild_at_le
#print axioms A211384Rounding.joint_mild_high
