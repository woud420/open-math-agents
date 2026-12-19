import A211384Track22Distance

/-!
# The distance to any failed test forces a large divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Crossing.cost_of_distance (h : Crossing p q z) (hi : 1<i) (hl : i≤z)
    (hd : d∣a i) (hf : ¬(test p q z).fits (proposal a i d z))
    (hm : 1<m) (ht : 2*m≤z-i+2) :
    a m<d+m := by
  have hu := Nat.div_add_mod (i-2) m
  have hv := Nat.mod_lt (i-2) (by omega : 0<m)
  have hy : (i-2)/m+2 ≤ z/m := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<m)).mpr
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_comm m 2]
    omega
  have hh := h.at_multiples hi hl hd hf hm
  have he := Nat.le_mul_of_pos_left (a m-m) (by omega : 0<z/m-((i-2)/m+1))
  omega

theorem Crossing.cost_of_multiple (h : Crossing p q z) (hi : 1<i) (hl : i≤z)
    (hd : d∣a i) (hf : ¬(test p q z).fits (proposal a i d z))
    (hm : 1<m) (he : i%m≤1) (ht : i+m≤z) :
    a m<d+m := by
  have hu := Nat.div_add_mod i m
  have hv : m*(i/m+1)≤z := by rw [Nat.mul_succ];omega
  have hh := h.block_distance hi hl hd hf hm (by omega : i-1≤m*(i/m)) hv
  rw [Nat.add_sub_cancel_left,Nat.one_mul] at hh
  omega

theorem Crossing.local_bound (h : Crossing p q z) (hi : 1<i) (hl : i≤z)
    (hd : d∣a i) (hf : ¬(test p q z).fits (proposal a i d z))
    (hm : 2*m≤a m) (hp : 1<m) (hb : d≤a m) : z-i+2<4*m := by
  apply Nat.lt_of_not_ge
  intro ht
  have hh := h.cost_of_distance hi hl hd hf (by omega : 1<2*m) (by omega)
  have ha := growth.scale (by omega : 0<m) 2
  omega

end A211384Rounding
#print axioms A211384Rounding.Crossing.cost_of_distance
#print axioms A211384Rounding.Crossing.cost_of_multiple
#print axioms A211384Rounding.Crossing.local_bound
