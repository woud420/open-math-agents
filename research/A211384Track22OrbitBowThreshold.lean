import A211384Track22OrbitBowTest

/-!
# A sharp threshold for an earlier unit increment using the remainder of the square scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_bow_threshold {D H K E F g : Nat}
    (hh : 0 < H)
    (hg : 0 < g) (he : F+g=E) (hd : D+1=K*g)
    (hf : r*D=H*F+(H-1)*g) :
    g=1 ↔ H*E ≤ r*(2*K-1)+1 := by
  have hi := Nat.le_mul_of_pos_left g hh
  have hv : r*D+g=H*E := by
    rw [hf,←he,Nat.mul_add,Nat.sub_mul,Nat.one_mul]
    omega
  constructor
  · intro hu
    rw [hu,Nat.mul_one] at hd
    have := Nat.mul_le_mul_left r (by omega : D ≤ 2*K-1)
    omega
  intro hu
  by_cases ht : 2 ≤ g
  · have ha := Nat.mul_le_mul_left K ht
    rw [Nat.mul_comm K 2] at ha
    have := Nat.mul_le_mul_left r (by omega : 2*K-1 ≤ D)
    omega
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_bow_threshold
