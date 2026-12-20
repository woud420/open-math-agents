import A211384Track22OriginRow

/-!
# Bounding the product of both terms before the two resets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem area_scale {T G A B : Nat} (_hg : 0<G) (hc : (j+1)*(G-T)≤G)
    (hv : T*A<G*B) :
    j*A<(j+1)*B := by
  have hs : j*G≤(j+1)*T := by
    rw [Nat.mul_sub,Nat.succ_mul j G] at hc
    omega
  have ht := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right A hs)
    (by rw [Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_left hv (by omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=G)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (by ac_rfl)))

theorem area_offset (hy : 8≤y) (hj : y<2*(j+1)) :
    (j+1)*((y+1)*(y+2))≤j*((y+7)*y) := by
  have hu := Nat.mul_le_mul_right y (by omega : y+3≤3*j)
  have hv := Nat.mul_le_mul_left j hy
  have hw : (j+1)*((y+1)*(y+2))+j*(4*y) =
      j*((y+7)*y)+(y+3)*y+2*j+2 := by grind
  rw [Nat.mul_assoc 3] at hu
  rw [Nat.mul_comm j 8] at hv
  rw [Nat.mul_left_comm j 4] at hw
  omega

theorem Peak.area_bound (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2)) :
    slots p q z*(a (p*z-1)*a (q*z-1))<
      (slots p q z+1)*(Q p (z-1)*Q q (z-1)*((a (z-1)+1)*(a (z-1)+2))) := by
  have hc := h.crossing (by omega)
  have ha := hc.area (by omega) hs hf
  rw [Nat.mul_assoc (G ..)] at ha
  refine area_scale hc.gpos hc.available (Nat.lt_of_lt_of_le ha ?_)
  rw [←Nat.mul_assoc (Q p (z-1)*_)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h.row_area hz hs hf))

theorem Peak.area_high (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) :
    a (p*z-1)*a (q*z-1)<Q p (z-1)*Q q (z-1)*((a (z-1)+7)*a (z-1)) := by
  have hy := step_base_size (by omega : 26≤z)
  apply Nat.lt_of_mul_lt_mul_left (a:=slots p q z)
  apply Nat.lt_of_lt_of_le (h.area_bound hz hs hf)
  rw [Nat.mul_left_comm (slots .. + 1),Nat.mul_left_comm (slots ..)]
  exact Nat.mul_le_mul_left _ (area_offset (by omega) hh)

end A211384Rounding
#print axioms A211384Rounding.area_scale
#print axioms A211384Rounding.area_offset
#print axioms A211384Rounding.Peak.area_bound
#print axioms A211384Rounding.Peak.area_high
