import A211384Track22OrbitCover

/-!
# The range of each deletion after removing a least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_delete_range (he : r*x≤3*w) (hi : x=s*i) (hs : 3≤s) :
    r*i≤w := by
  have hu := Nat.mul_le_mul_right (r*i) hs
  rw [Nat.mul_left_comm s,←hi] at hu
  omega

theorem orbit_delete_depth (he : r*x≤3*w) (hi : x=s*i)
    (hs : 3*t≤r*s) : t*i≤w := by
  have hu := Nat.mul_le_mul_right i hs
  rw [Nat.mul_assoc,Nat.mul_assoc,←hi] at hu
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_delete_range
#print axioms A211384Rounding.orbit_delete_depth
