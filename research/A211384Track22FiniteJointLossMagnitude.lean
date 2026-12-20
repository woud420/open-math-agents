import A211384Track22FiniteJointLossAmplify
import A211384Track22FiniteJointLossEighth

/-!
# At least one eighth of the logarithmic size remains for simultaneous amplification
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_surplus_room {f g l e y r : Nat}
    (hr : 0<r) (hd' : 0<f*g*l*e) (hf : f^8≤y) (hg : g^4≤y)
    (hl : (2*l)^4≤y) (he : e^4≤y)
    (hh : y<2*r) : y<residual r (f*g*l*e)^8 := by
  by_contra! hu
  have hx : (residual r (f*g*l*e)*f)^4≤y := by
    by_contra! hw
    have hk := Nat.pow_lt_pow_left hw (by decide : 2≠0)
    rw [←Nat.pow_mul,Nat.mul_pow,Nat.pow_two y] at hk
    exact Nat.not_lt_of_ge (Nat.mul_le_mul hu hf) hk
  have ht := joint_surge_room hl hx hg he
  have hd := (residual_spec hr).mp (Nat.dvd_refl (residual r (f*g*l*e)))
  have hp : 0<residual r (f*g*l*e)*(f*g*l*e) :=
    Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..) hr) hd'
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hp hd))
    (le_trans (Nat.le_of_eq (by ring)) ht)) hh

end A211384Rounding
#print axioms A211384Rounding.joint_surplus_room
