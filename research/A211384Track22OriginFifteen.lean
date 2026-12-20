import A211384Track22OriginShare

/-!
# A two-deletion obstruction at the third and the fifth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_fifteen (ht : 0<t)
    (hh : a (15*t-1)<b*(Q 2 (5*t)*Q 2 (3*t))) :
    a (3*t)*a (5*t)<b*a (6*t) := by
  have hi := Nat.lt_of_le_of_lt (term_mono (by omega : 2*(5*t)≤15*t-1)) hh
  rw [←quot 2 (5*t),Nat.mul_left_comm b] at hi
  have hu := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left hi)
    (positive (by omega : 0<3*t))
  rwa [Nat.mul_assoc b,quot,show 2*(3*t)=6*t by omega,Nat.mul_comm (a (5*t))] at hu

end A211384Rounding
#print axioms A211384Rounding.origin_fifteen
