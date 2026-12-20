import A211384Track22OriginCornerSeparation

/-!
# The square in the denominator of the cross comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem residual_coprime_pair (hx : 0<x) :
    Nat.Coprime (residual x y) (residual y x) := by
  rw [residual,residual,Nat.gcd_comm y x]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hx)

theorem residual_both_square (hx : 0<x) (hz : 0<z)
    (h₁ : d∣residual x y) (h₂ : d∣residual z w) :
    d^2∣residual (x*z) (y*w) := by
  have hc := ((coprime_sub h₁ (residual_coprime_pair hx)).mul_right
    (coprime_sub h₂ (residual_coprime_pair hz))).pow_left 2
  apply hc.dvd_of_dvd_mul_right
  have hh := (residual_spec (Nat.mul_pos hx hz) (v:=y*w)).mp (Nat.dvd_refl _)
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos (Nat.gcd_pos_of_pos_left y hx)
    (Nat.gcd_pos_of_pos_left w hz))
  rw [Nat.mul_assoc (residual (x*z) _),Nat.mul_mul_mul_comm (residual y x),
    Nat.gcd_comm x y,Nat.gcd_comm z w,residual_mul,residual_mul,Nat.pow_two]
  refine Nat.dvd_trans ?_ hh
  rw [Nat.mul_mul_mul_comm d d,Nat.gcd_comm y x,Nat.gcd_comm w z]
  have hl := Nat.mul_dvd_mul_right h₁ (Nat.gcd x y)
  have hr := Nat.mul_dvd_mul_right h₂ (Nat.gcd z w)
  rw [residual_mul] at hl hr
  exact Nat.mul_dvd_mul hl hr

theorem corner_actual_square (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j)
    (h₁ : i∣z) (h₂ : j∣z) :
    cornerActual p q z i j^2 ∣ residual
      (Q p i*Q q j) (Q p (q*j)*Q q (p*i)) := by
  apply residual_both_square (q_pos hp hi) (q_pos hq hj) (corner_actual_direct hp hq hi hj h₁ h₂)
  rw [corner_actual_swap]
  exact corner_actual_direct hq hp hj hi h₂ h₁

end A211384Rounding
#print axioms A211384Rounding.residual_coprime_pair
#print axioms A211384Rounding.residual_both_square
#print axioms A211384Rounding.corner_actual_square
