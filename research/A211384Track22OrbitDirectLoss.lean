import A211384Track22OrbitDirectRemainder

/-!
# Failure of the direct test measures a missing factor at the earlier increment
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_loss {E F K : Nat} (he : F < E) :
    Nat.gcd E (K*(F+1))=Nat.gcd E (K*(E-F-1)) := by
  have h₁ : K*(F+1)+K*(E-F-1)=K*E := by
    rw [←Nat.mul_add,show F+1+(E-F-1)=E by omega]
  apply Nat.dvd_antisymm
  · have ha := Nat.gcd_dvd_left E (K*(F+1))
    have hb := Nat.dvd_mul_left_of_dvd ha K
    rw [←h₁] at hb
    exact Nat.dvd_gcd ha ((Nat.dvd_add_iff_right (Nat.gcd_dvd_right ..)).mpr hb)
  have ha := Nat.gcd_dvd_left E (K*(E-F-1))
  have hb := Nat.dvd_mul_left_of_dvd ha K
  rw [←h₁] at hb
  exact Nat.dvd_gcd ha ((Nat.dvd_add_iff_left (Nat.gcd_dvd_right ..)).mpr hb)

theorem orbit_direct_loss_bound {E F K R : Nat} (he : F < E)
    (hl : Nat.gcd E R=Nat.gcd E (K*(F+1)))
    (hf : E ≠ F+1) :
    E ≤ residual E R*(Nat.gcd E K*(E-F-1)) := by
  rw [orbit_direct_loss he] at hl
  have hv : residual E K ∣ residual E R*(E-F-1) := by
    rw [residual_spec (by omega : 0 < E),Nat.mul_assoc,Nat.mul_comm (E-F-1)]
    apply Nat.dvd_trans _ (Nat.mul_dvd_mul_left (residual E R) (Nat.gcd_dvd_right E (K*(E-F-1))))
    rw [←hl,residual_mul]
    exact Nat.dvd_refl _
  have hh := Nat.le_of_dvd (Nat.mul_pos (by
    apply Nat.pos_of_mul_pos_right (b:=Nat.gcd E R)
    rw [residual_mul];omega : 0 < residual E R) (by omega : 0 < E-F-1)) hv
  have ht := Nat.mul_le_mul_right (Nat.gcd E K) hh
  rw [residual_mul,Nat.mul_assoc,Nat.mul_comm (E-F-1)] at ht
  exact ht

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_loss
#print axioms A211384Rounding.orbit_direct_loss_bound
