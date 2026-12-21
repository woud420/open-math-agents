import A211384Track22OrbitReverseCost
import A211384Track22Back
import A211384Track22TopScale

/-!
# A large chain multiplier bounds the growth at its own index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_reverse_predecessor (hn : 3≤n) {k : Nat}
    (hm : k≤multiplier n) :
    (k-1)*a n≤k*a (n-1) := by
  have ht := Nat.mul_le_mul_right (modulus n) hm
  rw [multiplier_eq (by omega)] at ht
  have hv := Nat.mul_le_mul_left k (step_le hn)
  rw [Nat.mul_add] at hv
  rw [Nat.sub_mul,Nat.one_mul]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_reverse_predecessor
