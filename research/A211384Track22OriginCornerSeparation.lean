import A211384Track22OriginCornerActual

/-!
# Separation in the original and updated rows from a single pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_actual_same (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    cornerActual p q z z z=lossDiv p q z := (loss_terms hp hq hz).symm

theorem corner_actual_pair (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : 0< i) (hj : 0<j) (h₁ : i∣z) (h₂ : j∣z) :
    cornerActual p q z i j ∣ residual (Q p z) (Q p (q*j)) ∧
    cornerActual p q z i j ∣ residual (Q p i) (Q p (q*z)) :=
  ⟨Nat.dvd_trans (corner_actual_move hp hq hi hj h₁ (Nat.dvd_refl _) hz hj)
      (corner_actual_direct hp hq hz hj (Nat.dvd_refl _) h₂),
    Nat.dvd_trans (corner_actual_move hp hq hi hj (Nat.dvd_refl _) h₂ hi hz)
      (corner_actual_direct hp hq hi hz h₁ (Nat.dvd_refl _))⟩

theorem corner_actual_split (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j)
    (h₁ : i∣z) (h₂ : j∣z) :
    cornerActual p q z i j ∣ lossDiv p q i*residual (Q p (q*i)) (Q p (q*j)) ∧
    cornerActual p q z i j ∣ residual (Q p i) (Q p j)*lossDiv p q j := by
  have he := corner_actual_direct hp hq hi hj h₁ h₂
  exact ⟨Nat.dvd_trans he (residual_route (q_pos hp hi) (q_pos hp (Nat.mul_pos hq hi))),
    Nat.dvd_trans he (residual_route (q_pos hp hi) (q_pos hp hj))⟩

theorem corner_actual_separate (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j)
    (h₁ : i∣z) (h₂ : j∣z) (hu : lossDiv p q i∣u) (hv : lossDiv p q j∣u) :
    residual (cornerActual p q z i j) u ∣
      Nat.gcd (residual (Q p i) (Q p j)) (residual (Q p (q*i)) (Q p (q*j))) := by
  have hh := corner_actual_split hp hq hi hj h₁ h₂
  have hd := Nat.pos_of_dvd_of_pos
    (residual_dvd (a (p*i)*a (q*j)) (a z*a (p*q*z)))
    (Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj)))
  apply Nat.dvd_gcd
  · exact (residual_spec hd).mpr (Nat.dvd_trans hh.2 (Nat.mul_dvd_mul_left _ hv))
  apply (residual_spec hd).mpr
  rw [Nat.mul_comm _ u]
  exact Nat.dvd_trans hh.1 (Nat.mul_dvd_mul_right hu _)

end A211384Rounding
#print axioms A211384Rounding.corner_actual_same
#print axioms A211384Rounding.corner_actual_pair
#print axioms A211384Rounding.corner_actual_split
#print axioms A211384Rounding.corner_actual_separate
