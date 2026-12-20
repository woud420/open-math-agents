import A211384Track22OriginCornerMove

/-!
# Charging only the portion surviving a single global cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_strip_pair (hu : 0<u) (hv : 0<v) (hd : v∣u) :
    residual v b∣residual u b :=
  corner_restrict hv hu hd (Nat.dvd_refl _)

theorem corner_strip_gain (hu : 0<u) (hv : 0<v) :
    residual (u*v) b ∣ Nat.gcd (residual (u*v) b) u * residual v b := by
  have ht := Nat.pos_of_dvd_of_pos (residual_dvd v b) hv
  have h₁ := corner_strip_pair (Nat.mul_pos hu hv) hv (Nat.dvd_mul_left ..) (b:=b)
  have h₂ : residual (u*v) b∣u*residual v b := by
    rw [residual_spec (Nat.mul_pos hu hv),Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left _ ((residual_spec hv).mp (Nat.dvd_refl _))
  obtain ⟨r,hr⟩ := h₁
  rw [hr,Nat.mul_comm (residual v b)] at h₂ ⊢
  exact Nat.mul_dvd_mul_right (Nat.dvd_gcd (Nat.dvd_mul_right ..)
    (Nat.dvd_of_mul_dvd_mul_right ht h₂)) _

theorem corner_strip_discount (hu : 0<u) (hv : 0<v) (hd : v∣c*b)
    (hh : Nat.gcd (residual (u*v) b) u∣d) :
    u*v∣d*c*b := by
  rw [←residual_spec hv] at hd
  rw [←residual_spec (Nat.mul_pos hu hv)]
  exact Nat.dvd_trans (corner_strip_gain hu hv) (Nat.mul_dvd_mul hh hd)

end A211384Rounding
#print axioms A211384Rounding.corner_strip_pair
#print axioms A211384Rounding.corner_strip_gain
#print axioms A211384Rounding.corner_strip_discount
