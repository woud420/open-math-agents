import A211384Track22OriginCornerLink
import A211384Track22DebtCross

/-!
# Transferring a corner to a different pair at the same product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_exchange_left (hp : 0<p) (hq : 0<q) (hi : 0< i) (hj : 0<j) (hz : 0<z)
    (hh : i∣z) (he : j∣z) (hr : z=r*i) :
    cornerRaw p q z i j∣lossDiv p q i*requirement p r (q*i) := by
  have hr' := Nat.pos_of_mul_pos_right (show 0<r*i by omega)
  have hh' := Nat.mul_pos hp hi
  have h₂ : a (p*i)*a (q*i)∣lossDiv p q i*(a i*a (p*q*i)) :=
    (residual_spec (Nat.mul_pos (positive hh') (positive (Nat.mul_pos hq hi)))).mp
      (by rw [←loss_terms hp hq hi];exact Nat.dvd_refl _)
  have h₃ := (need_spec hp hr' (Nat.mul_pos hq hi)).mp
    (Nat.dvd_refl (requirement p r (q*i)))
  rw [Nat.mul_assoc p r,Nat.mul_left_comm r q i,←hr,←Nat.mul_assoc p q,←Nat.mul_assoc p q] at h₃
  apply (residual_spec (Nat.mul_pos (positive hh') (positive (Nat.mul_pos hq hj)))).mpr
  apply Nat.dvd_of_mul_dvd_mul_right (positive (Nat.mul_pos hq hi))
  rw [Nat.mul_right_comm (a (p*i))]
  apply Nat.dvd_trans (Nat.mul_dvd_mul h₂ (divides (Nat.mul_dvd_mul_left q he)))
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.dvd_trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul (divides hh) h₃))
    ⟨1,by rw [Nat.mul_one];ac_rfl⟩

end A211384Rounding
#print axioms A211384Rounding.corner_exchange_left
