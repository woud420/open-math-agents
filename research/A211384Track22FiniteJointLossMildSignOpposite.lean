import A211384Track22FiniteJointLossMildSignCommon

/-!
# Residue tests including the opposite prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_sign_forty (he : z.primeFactors={5,7,11,13,17,19})
    (ht : d<41*(z/5)) (hu : 41*(z/5)≤d+3) (hd : 0<d) :
    JointSign d (13*19*41) := by
  have hm := Nat.mul_dvd_mul_left 41 (joint_sign_spine he)
  exact joint_sign_test ht hu hd (dvd_trans (by decide) hm)
    (by norm_num) (by norm_num) (by norm_num)

theorem joint_sign_three (he : z.primeFactors={5,7,11,13,17,19})
    (ht : d<43*(z/5)) (hu : 43*(z/5)≤d+3) (hd : 0<d) :
    JointSign d (7*11*43) := by
  have hm := Nat.mul_dvd_mul_left 43 (joint_sign_spine he)
  exact joint_sign_test ht hu hd (dvd_trans (by decide) hm)
    (by norm_num) (by norm_num) (by norm_num)

theorem joint_sign_seven (he : z.primeFactors={5,7,11,13,17,19})
    (ht : d<47*(z/5)) (hu : 47*(z/5)≤d+3) (hd : 0<d) :
    JointSign d 47 := by
  have hm := Nat.mul_dvd_mul_left 47 (joint_sign_spine he)
  exact joint_sign_test ht hu hd (dvd_trans (by decide) hm)
    (by norm_num) (by norm_num) (by norm_num)

end A211384Rounding
#print axioms A211384Rounding.joint_sign_forty
#print axioms A211384Rounding.joint_sign_three
#print axioms A211384Rounding.joint_sign_seven
