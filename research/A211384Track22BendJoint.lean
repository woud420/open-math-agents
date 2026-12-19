import A211384Track22BendSquare

/-!
# Two resets require a large jump at the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Crossing.other_product (h : Crossing p q z) :
    G p q z*(a (p*(z-1))*a (q*(z-1))) <
      T p q z*((Q p z*Q q z*a z)*a (z-1)) := by
  have hz := h.hz
  have hh := Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_add_of_pos_right (positive (Nat.mul_pos
        (by have := h.hp;omega : 0<p) (by have := h.hq;omega : 0<q)))) h.gpos)
      (Nat.le_trans h.reserve (Nat.mul_le_mul_right _
        (top_bound h.hp h.hq h.hz h.drop))))
    (positive (by omega : 0<z-1))
  rw [←quot p (z-1),←quot q (z-1),Nat.mul_mul_mul_comm (Q p (z-1)),
    ←Nat.mul_assoc _ (a (z-1)),←Nat.mul_assoc (G ..),←Nat.mul_assoc (T ..)]
  exact hh

theorem Crossing.joint (h : Crossing p q z)
    (hp : a (p*z)=modulus (p*z)) (hq : a (q*z)=modulus (q*z))
    (hs : share p q z b) :
    4*(G p q z)^3*(b*b)<(G p q z-T p q z)^2*T p q z*(a z*a (z-1)) := by
  have hh := h.shared_product hs
  rw [←reset_quotient hp,←reset_quotient hq] at hh
  have ht : T p q z<G p q z := Nat.lt_of_le_of_lt
    (Nat.div_mul_le_self ..) (by have := h.gpos;omega : G p q z-1<G p q z)
  have hi := Nat.mul_le_mul_left (G p q z) hh
  rw [Nat.mul_left_comm _ (_*_) (a (p*(z-1))*a (q*(z-1)))] at hi
  have ho := Nat.lt_of_le_of_lt hi (Nat.mul_lt_mul_of_pos_left h.other_product
    (Nat.mul_pos (by omega) (by omega)))
  apply Nat.lt_of_mul_lt_mul_right (a:=Q p z*Q q z)
  rw [Nat.pow_succ,Nat.pow_two,Nat.pow_two]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ho (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Crossing.other_product
#print axioms A211384Rounding.Crossing.joint
