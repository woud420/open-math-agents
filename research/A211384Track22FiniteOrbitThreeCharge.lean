import A211384Track22FiniteOrbitThreeFit

/-!
# Repeating the slot charge at the reset just above the three lower corners
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_three_charge (h : Peak p p (r*s*x))
    (hr : r≤p) (hs : s≤p) (hp : p≤x) (hf : OriginTriangleFit p r s)
    (hz : 27≤r*s*x)
    (hd : a (r*s*x-1)*a (p*(r*s*x-1))≤7*a (p*(r*s*x))) :
    a (r*s*x)*a (p*x)<7*a (r*s*x-1)*originTriangle p r s x := by
  have hv := h.orbit_three_cross hr hs
  have ha := lt_of_lt_of_le hv (Nat.mul_le_mul_left _ (h.orbit_three_fit hp hf))
  have hb := Nat.mul_lt_mul_of_pos_left ha (positive (by omega : 0<r*s*x-1))
  have he := Nat.mul_le_mul_right (originTriangle p r s x * a (r*s*x-1)^2) hd
  apply Nat.lt_of_mul_lt_mul_left (a:=a (p*(r*s*x))*a (r*s*x-1))
  nlinarith only [hb,he]

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_three_charge
