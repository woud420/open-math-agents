import A211384Track22OrbitStrideThree

/-!
# The triple predecessor controls a number of jumps linear in the smaller prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_stride_top (h : Peak p q (w+1)) (hw : 5≤w)
    (hi : 2≤ i) (hp : 6*i≤p+2) (hp' : p≤2*w)
    (hq : 4*(p-1)*i≤q) :
    a (w+1)^(i+1)<a w^i*a (3*w) := by
  have hd := Nat.le_mul_of_pos_left w (by omega : 0< i)
  have hv : 6*(p-1)+4*i≤4*(p-1)*i := by
    have hj := Nat.mul_le_mul_left (p-1) (show 6+1≤4*i by omega)
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm (p-1) 4] at hj
    omega
  have ht : 6*(p-1)*w+4*(i*w)≤q*(w+1) := by
    rw [←Nat.mul_assoc 4,←Nat.add_mul,Nat.mul_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right w (Nat.le_trans hv hq)) (by omega)
  have h₁ := h.orbit_stride_three hw (by omega) (by omega : 1< i*w) ht
  have h₂ := h.orbit_stride_double (by omega : 1<w)
    (by rw [Nat.add_mul,Nat.mul_succ];omega) (by omega : 0< i) hp
    (by rw [Nat.mul_succ]; exact Nat.le_trans (Nat.mul_le_mul_right w hq) (by omega))
  rw [Nat.pow_succ]
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h₂)
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left h₁ (Nat.pow_pos (positive (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_stride_top
