import A211384Track22OriginCornerRiseCost

/-!
# A quotient gain after one more prime step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem mirror_rise_path (hp : 0<p) (hr : 0<r) (hx : 0<x) :
    riseNum p p (r*x)∣riseNum p p x*(Q r (p*(p*x))*lossDiv p r x) := by
  have h₁ := q_pos hp (Nat.mul_pos hp (Nat.mul_pos hr hx))
  have h₂ := q_pos hp (Nat.mul_pos hp hx)
  have h₃ := q_pos hp hx
  have hd : Q p (p*(r*x))∣Q r (p*(p*x))*Q p (p*x) := by
    apply Nat.dvd_of_mul_dvd_mul_right (positive (Nat.mul_pos hp hx))
    rw [Nat.mul_assoc,quot,quot,Nat.mul_left_comm r p,Nat.mul_left_comm r p x,
      ←quot p (p*(r*x))]
    apply Nat.mul_dvd_mul_left
    rw [Nat.mul_left_comm p r]
    exact divides (Nat.dvd_mul_left ..)
  apply (residual_spec h₁).mpr
  apply Nat.dvd_trans hd
  rw [Nat.mul_left_comm (riseNum ..),Nat.mul_assoc (Q r _)]
  apply Nat.mul_dvd_mul_left
  have ha := (residual_spec h₂ (v:=Q p x)).mp (Nat.dvd_refl _)
  have hb := (residual_spec h₃ (v:=Q p (r*x))).mp (Nat.dvd_refl _)
  rw [Nat.mul_assoc]
  exact Nat.dvd_trans ha (Nat.mul_dvd_mul_left _ hb)

end A211384Rounding
#print axioms A211384Rounding.mirror_rise_path
