import A211384Track22JointFixedOuter

/-!
# Paying for up to three consecutive deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem forty_square (hp : 0<b) (ha : 0<y) (he : y^5≤b^23*t^2) :
    y^2≤b^28*t := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right ha (by decide)) (Nat.le_trans he
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))))

theorem forty_intermediate (hp : 0<b) (ha : 0<z)
    (he : y^3≤b^10*z^2) : (y^2*z)^2≤b^32*z^5 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
  rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul,show 2*(2*3)=3*4 by decide,Nat.pow_mul y,
    Nat.mul_pow (b^32),←Nat.pow_mul b,←Nat.pow_mul z]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 4))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul, Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hp (by decide)) (Nat.pow_le_pow_right ha (by decide))

set_option exponentiation.threshold 500 in
theorem forty_intermediate_two (hp : 0<b) (ha : 0<z)
    (he : y^3≤b^10*z^2) (hf : z^8≤b^31*t^5) : (y^2*z)^2≤b^32*t^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 15≠0)).mp
  rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul,show 2*(2*15)=3*20 by decide,Nat.pow_mul y,
    Nat.mul_pow (b^32),←Nat.pow_mul b,←Nat.pow_mul t]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 20))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.pow_le_pow_right ha (by decide : 2*20+2*15≤8*9))
    (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hf 9 : z^(8*9)≤(b^31*t^5)^9)))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))

theorem forty_seal (hp : 0<b) (he : y^2≤b^32*t^3) (hf : t^5≤b^23*u^2) :
    y*t≤b^28*u := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [Nat.mul_pow,Nat.mul_pow (b^28),←Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right _ he)
  rw [Nat.mul_assoc,←Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ hf)
  rw [←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))

theorem forty_seal_one (hp : 0<b) (ha : 0<z)
    (he : y^3≤b^10*z^2) (hf : z^5≤b^23*t^2) :
    y^2*z≤b^28*t := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [Nat.mul_pow (b^28),←Nat.pow_mul]
  apply Nat.le_trans (forty_intermediate hp ha he)
  apply Nat.le_trans (Nat.mul_le_mul_left _ hf)
  rw [←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))

theorem forty_seal_two (hp : 0<b) (ha : 0<z)
    (he : y^3≤b^10*z^2) (hf : z^8≤b^31*t^5) (hg : t^5≤b^23*u^2) :
    y^2*z*t≤b^28*u :=
  forty_seal hp (forty_intermediate_two hp ha he hf) hg

end A211384Rounding
#print axioms A211384Rounding.forty_square
#print axioms A211384Rounding.forty_seal_one
#print axioms A211384Rounding.forty_seal_two
