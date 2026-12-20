import A211384Track22FiniteCornerNetJoint
import A211384Track22OriginRungCover

/-!
# Test every pair against a third proper divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def thirdDebt (p q z i j w : Nat) :=
  residual (a (p*i)*a (q*j)) (a z*a (p*q*w))

def thirdCut (p q z i j : Nat) :=
  z.properDivisors.gcd (thirdDebt p q z i j)

theorem third_debt_pos (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) :
    0<thirdDebt p q z i j w :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj)))

theorem corner_raw_third (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : 0< i) (hj : 0<j) :
    cornerRaw p q z i j∣thirdCut p q z i j := by
  apply Finset.dvd_gcd
  intro w hw
  have hh := (corner_row_iff hz).mp hw
  have hv := Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj))
  have ht := Nat.mul_pos hp hq
  have hd : a (p*q*w)∣modulus (p*q*z) :=
    (part_spec _ _ _).mp (Nat.dvd_refl _) _ (Nat.mul_pos ht hh.1)
      (Nat.mul_lt_mul_of_pos_left hh.2.1 ht) (Nat.mul_dvd_mul_left _ hh.2.2)
  exact corner_restrict hv hv (Nat.dvd_refl _) (Nat.mul_dvd_mul_left _ hd)

theorem corner_third_dvd (hz : 0<z) (hw : CornerIndex z w) :
    thirdCut p q z i j ∣ thirdDebt p q z i j w :=
  Finset.gcd_dvd ((corner_row_iff hz).mpr hw)

end A211384Rounding
#print axioms A211384Rounding.third_debt_pos
#print axioms A211384Rounding.corner_raw_third
#print axioms A211384Rounding.corner_third_dvd
