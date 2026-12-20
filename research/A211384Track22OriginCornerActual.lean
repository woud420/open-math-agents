import A211384Track22OriginCornerAcross

/-!
# Crossing the two earlier quotients at every source pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cornerActual (p q z i j : Nat) :=
  residual (a (p*i)*a (q*j)) (a z*a (p*q*z))

theorem corner_actual_swap (p q z i j : Nat) :
    cornerActual p q z i j=cornerActual q p z j i := by
  rw [cornerActual,cornerActual,Nat.mul_comm p q,Nat.mul_comm (a (p*i))]

theorem corner_actual_strip (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : 0< i) (hj : 0<j) :
    cornerActual p q z i j=residual (cornerRaw p q z i j) (multiplier (p*q*z)) := by
  rw [cornerActual,cornerRaw,←residual_cancel (Nat.mul_pos (positive (Nat.mul_pos hp hi))
    (positive (Nat.mul_pos hq hj))),Nat.mul_assoc (a z),Nat.mul_comm (modulus _),
    multiplier_eq (Nat.mul_pos (Nat.mul_pos hp hq) hz)]

theorem corner_actual_direct (hp : 0<p) (hq : 0<q)
    (hi : 0< i) (hj : 0<j) (h₁ : i∣z) (h₂ : j∣z) :
    cornerActual p q z i j∣residual (Q p i) (Q p (q*j)) := by
  have he := Nat.mul_pos (positive hi) (positive (Nat.mul_pos hq hj))
  rw [←residual_scale (q_pos hp hi) he,←Nat.mul_assoc (Q p i),quot,
    Nat.mul_left_comm (Q p (q*j)),quot,←Nat.mul_assoc p q]
  have hv := Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj))
  exact corner_restrict hv hv (Nat.dvd_refl _) (Nat.mul_dvd_mul
    (divides h₁) (divides (Nat.mul_dvd_mul_left _ h₂)))

theorem corner_actual_move (hp : 0<p) (hq : 0<q)
    (hi : 0< i) (hj : 0<j) (h₁ : i∣w) (h₂ : j∣s) (hw : 0<w) (hs : 0<s) :
    cornerActual p q z i j∣cornerActual p q z w s := by
  have hu := Nat.mul_pos (positive (Nat.mul_pos hp hi)) (positive (Nat.mul_pos hq hj))
  exact corner_restrict hu (Nat.mul_pos (positive (Nat.mul_pos hp hw))
    (positive (Nat.mul_pos hq hs))) (Nat.mul_dvd_mul
    (divides (Nat.mul_dvd_mul_left _ h₁)) (divides (Nat.mul_dvd_mul_left _ h₂))) (Nat.dvd_refl _)

end A211384Rounding
#print axioms A211384Rounding.corner_actual_swap
#print axioms A211384Rounding.corner_actual_strip
#print axioms A211384Rounding.corner_actual_direct
#print axioms A211384Rounding.corner_actual_move
