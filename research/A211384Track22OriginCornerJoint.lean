import A211384Track22OriginCornerSquare
import A211384Track22OriginCornerLink

/-!
# Two earlier tests before evaluating the final modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_raw_direct (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j)
    (h₁ : i∣z) (h₂ : j∣z) (hl : j<z) :
    cornerRaw p q z i j∣residual (Q p i) (Q p (q*j)) := by
  have he := Nat.mul_pos (positive hi) (positive (Nat.mul_pos hq hj))
  rw [←residual_scale (q_pos hp hi) he,←Nat.mul_assoc (Q p i),quot,
    Nat.mul_left_comm (Q p (q*j)),quot,←Nat.mul_assoc p q]
  have hv := Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj))
  have ht := Nat.mul_pos hp hq
  have hd : a (p*q*j)∣modulus (p*q*z) :=
    (part_spec _ _ _).mp (Nat.dvd_refl _) _ (Nat.mul_pos ht hj)
      (Nat.mul_lt_mul_of_pos_left hl ht) (Nat.mul_dvd_mul_left _ h₂)
  exact corner_restrict hv hv (Nat.dvd_refl _) (Nat.mul_dvd_mul (divides h₁) hd)

def cornerJoint (p q i j : Nat) :=
  Nat.gcd (residual (Q p i) (Q p (q*j))) (residual (Q q j) (Q q (p*i)))

def cornerSquare (p q i j : Nat) :=
  residual (Q p i*Q q j) (Q p (q*j)*Q q (p*i))

theorem corner_raw_joint (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j)
    (h₁ : i∣z) (h₂ : j∣z) (hl : i<z) (hr : j<z) :
    cornerRaw p q z i j∣cornerJoint p q i j := by
  apply Nat.dvd_gcd (corner_raw_direct hp hq hi hj h₁ h₂ hr)
  rw [corner_link_swap]
  exact corner_raw_direct hq hp hj hi h₂ h₁ hl

theorem corner_joint_square (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) :
    cornerJoint p q i j^2 ∣ cornerSquare p q i j :=
  residual_both_square (q_pos hp hi) (q_pos hq hj) (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

end A211384Rounding
#print axioms A211384Rounding.corner_raw_direct
#print axioms A211384Rounding.corner_raw_joint
#print axioms A211384Rounding.corner_joint_square
