import A211384Track22DebtBack

/-!
# Writing the denominator without any choice of orientation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem residual_scale (hu : 0<u) (hc : 0<c) :
    residual (u*c) (v*c)=residual u v := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left (v*c) (Nat.mul_pos hu hc))
  rw [residual_mul,Nat.gcd_mul_right,←Nat.mul_assoc,residual_mul]

theorem loss_terms (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    lossDiv p q z=residual (a (p*z)*a (q*z)) (a z*a (p*q*z)) := by
  unfold lossDiv
  rw [←residual_scale (q_pos hp hz) (Nat.mul_pos (positive hz) (positive (Nat.mul_pos hq hz))),
    ←Nat.mul_assoc,quot,Nat.mul_left_comm (Q p (q*z)),quot,Nat.mul_assoc p q]

theorem residual_cancel (hu : 0<u) :
    residual u (w*c) = residual (residual u w) c := by
  have hi := Nat.pos_of_dvd_of_pos (residual_dvd u w) hu
  have hh (d : Nat) : residual u (w*c) ∣ d ↔ residual (residual u w) c ∣ d := by
    rw [residual_spec hu,residual_spec hi,residual_spec hu,Nat.mul_comm w c,Nat.mul_assoc]
  exact Nat.dvd_antisymm ((hh _).mpr (Nat.dvd_refl _)) ((hh _).mp (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.residual_scale
#print axioms A211384Rounding.loss_terms
#print axioms A211384Rounding.residual_cancel
