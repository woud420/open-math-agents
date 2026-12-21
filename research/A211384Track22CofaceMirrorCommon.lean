import A211384Track22CofaceMirrorRoute

/-!
# An exact intersection bound by two earlier denominators and a third gcd
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem mirror_rise_gcd (hp : 0<p) (hr : 0<r) (hs : 0<s) (hx : 0<x) :
    Nat.gcd (riseNum p p (r*x)) (riseNum p p (s*x))∣
    riseNum p p x*(G r s (p*(p*x))*Nat.lcm (lossDiv p r x) (lossDiv p s x)) := by
  let L := Nat.lcm (lossDiv p r x) (lossDiv p s x)
  have h₁ : riseNum p p (r*x)∣riseNum p p x*(Q r (p*(p*x))*L) :=
    Nat.dvd_trans (mirror_rise_path hp hr hx)
      (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_left ..)))
  have h₂ : riseNum p p (s*x)∣riseNum p p x*(Q s (p*(p*x))*L) :=
    Nat.dvd_trans (mirror_rise_path hp hs hx)
      (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ (Nat.dvd_lcm_right ..)))
  have ht := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left _ (riseNum p p (s*x))) h₁)
    (Nat.dvd_trans (Nat.gcd_dvd_right ..) h₂)
  rw [Nat.gcd_mul_left,Nat.gcd_mul_right] at ht
  exact ht

end A211384Rounding
#print axioms A211384Rounding.mirror_rise_gcd
