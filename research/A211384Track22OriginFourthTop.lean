import A211384Track22OriginFourthScale

/-!
# Eleven powers at the top modulus for odd sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.fourth_top (h : Peak p q z) (hz : 27≤z)
    (hp : 3≤p) (hq : 3≤q) (hh : a (z-1)<2*(slots p q z+1))
    (hc : a (z-1)^4<3*multiplier (p*q*z)*c*a z) :
    a (z-1)^11<81*multiplier (p*q*z)^5*c^3*modulus (p*q*z) := by
  have ht := (h.fourth_slot hz hp hh hc).2.2
  have hh' : a (z-1)<2*(slots q p z+1) := by rwa [slots_swap]
  have hu := (h.symm.fourth_slot hz hq hh' (c:=c) (by rwa [Nat.mul_comm q p])).1
  rw [Nat.mul_comm q p] at hu
  have hv := Nat.mul_lt_mul_of_lt_of_lt ht hu
  rw [show 11=8+3 by decide,Nat.pow_add]
  apply Nat.lt_of_lt_of_eq hv
  have he : Q q (p*z)*a (p*z)=multiplier (p*q*z)*modulus (p*q*z) := by
    rw [quot,←Nat.mul_assoc q p,Nat.mul_comm q p,multiplier_eq
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))]
  rw [show 5=3+1+1 by decide,Nat.pow_succ _ 4,Nat.pow_succ _ 3,
    Nat.pow_succ c 2,show 81=27*3 by decide,
    show 27*3*(multiplier (p*q*z)^3*multiplier (p*q*z)*multiplier (p*q*z))*
      (c^2*c)*modulus (p*q*z)=
      27*3*(multiplier (p*q*z)^3*multiplier (p*q*z))*(c^2*c)*
      (multiplier (p*q*z)*modulus (p*q*z)) by ac_rfl,←he]
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.fourth_top
