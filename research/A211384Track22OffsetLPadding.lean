import A211384Track22OffsetLOrbit

/-!
# An odd rectangle fits into every strict comparison after scaling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_plan (hc : 0<c) (hm : 8*b*b<m)
    (hx : x≤b) (hy : y≤b) (hb : c≤b)
    (hh : x*y<c*d) (hi : i*c≤m*x+2*c) (hj : j*c≤m*y+2*c) :
    i*(j*c)<m*(m*d) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=c)
  have h₀ : 0<b := Nat.lt_of_lt_of_le hc hb
  have h₁ : b≤m := by
    have hv := Nat.le_mul_of_pos_left b (by omega : 0<8*b)
    omega
  have h₂ : (m*x)*(2*c)≤2*(m*(b*b)) := by
    rw [show m*x*(2*c)=2*(m*(x*c)) by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hx hb))
  have h₃ : (2*c)*(m*y)≤2*(m*(b*b)) := by
    rw [show 2*c*(m*y)=2*(m*(y*c)) by ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hy hb))
  have h₄ : (2*c)*(2*c)≤4*(m*(b*b)) := by
    rw [show 2*c*(2*c)=4*(c*c) by rw [Nat.mul_mul_mul_comm]]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul hb hb)
      (Nat.le_mul_of_pos_left _ (by omega : 0<m)))
  have hu := Nat.mul_lt_mul_of_pos_left hm (by omega : 0<m)
  rw [Nat.mul_assoc 8 b b,Nat.mul_left_comm m 8] at hu
  have hv := Nat.mul_le_mul_left m (Nat.mul_le_mul_left m
    (show x*y+1≤c*d by omega))
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at hv
  have hw := Nat.mul_le_mul hi hj
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,
    show m*x*(m*y)=m*(m*(x*y)) by ac_rfl] at hw
  rw [show i*(j*c)*c=i*c*(j*c) by ac_rfl,
    show m*(m*d)*c=m*(m*(c*d)) by ac_rfl]
  omega

end A211384Rounding
#print axioms A211384Rounding.offset_plan
