import A211384Track22DebtAll

/-!
# Measuring the required multiplier before rounding the top term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def requirement (p q z : Nat) :=
  residual (a (p*z)*a (q*z)) (a z*modulus (p*q*z))

theorem need_spec (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    requirement p q z∣b ↔ a (p*z)*a (q*z)∣b*(a z*modulus (p*q*z)) :=
  residual_spec (Nat.mul_pos (positive (Nat.mul_pos hp hz)) (positive (Nat.mul_pos hq hz)))

theorem need_greedy (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    lossDiv p q z=residual (requirement p q z) (multiplier (p*q*z)) := by
  rw [loss_terms hp hq hz,←multiplier_eq (Nat.mul_pos (Nat.mul_pos hp hq) hz),
    Nat.mul_comm (multiplier _),←Nat.mul_assoc (a z),residual_cancel
      (Nat.mul_pos (positive (Nat.mul_pos hp hz)) (positive (Nat.mul_pos hq hz)))]
  rfl

theorem need_bigger (hp : 0<p) (hq : 0<q) (hz : 0<z) (hl : Q p (q*z)<Q p z) :
    multiplier (p*q*z)<requirement p q z := by
  have hi := Nat.mul_pos (positive (Nat.mul_pos hp hz)) (positive (Nat.mul_pos hq hz))
  have hh := (need_spec (p:=p) (q:=q) (z:=z) hp hq hz).mp
    (Nat.dvd_refl (requirement p q z))
  have hj : 0<requirement p q z := Nat.pos_of_dvd_of_pos (residual_dvd ..) hi
  have hm := Nat.le_of_dvd (Nat.mul_pos hj (Nat.mul_pos (positive hz) (modulus_pos _))) hh
  apply Nat.lt_of_mul_lt_mul_right (a:=a z*modulus (p*q*z))
  refine Nat.lt_of_lt_of_le ?_ hm
  rw [Nat.mul_left_comm,multiplier_eq (Nat.mul_pos (Nat.mul_pos hp hq) hz),
    ←quot p z,Nat.mul_assoc (Q p z),Nat.mul_left_comm (Q p z)]
  exact Nat.mul_lt_mul_of_pos_left ((value_top hq hz).mp hl) (positive hz)

end A211384Rounding
#print axioms A211384Rounding.need_spec
#print axioms A211384Rounding.need_greedy
#print axioms A211384Rounding.need_bigger
