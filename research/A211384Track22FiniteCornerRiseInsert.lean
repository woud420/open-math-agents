import A211384Track22OriginCornerRiseShare
import A211384Track22FiniteCornerRiseSmall

/-!
# The marginal price of one earlier quotient in an arbitrary ordering
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem rise_insert_lcm (hp : 0<p) (hq : 0<q) (hi : 0< i) :
    riseFloor p q z (insert i l) =
      residual (riseNum p q i) (riseSideCost p q z i*riseFloor p q z l)*riseFloor p q z l := by
  have hv := Nat.pos_of_dvd_of_pos (residual_dvd (riseNum p q i) (riseSideCost p q z i))
    (rise_num_pos hp hq hi)
  rw [residual_cancel (rise_num_pos hp hq hi),rise_residual_lcm hv]
  exact Finset.lcm_insert ..

theorem rise_insert_debt (hp : 0<p) (hi : 0< i) :
    debtLCM p q (insert i l) =
      residual (lossDiv p q i) (debtLCM p q l)*debtLCM p q l := by
  rw [rise_residual_lcm (loss_pos hp hi)]
  exact Finset.lcm_insert ..

def RiseCollision (p q z i : Nat) (l : Finset Nat) :=
  residual (riseNum p q i) (riseSideCost p q z i*riseFloor p q z l) <
    residual (lossDiv p q i) (debtLCM p q l)

theorem Peak.rise_collision (h : Peak p q z)
    (hi : CornerIndex z i) (hi' : 1< i) (hc : RiseCollision p q z i l) :
    Nat.gcd (lossDiv p q i) (debtLCM p q l) <
    Nat.gcd (riseNum p q i) (riseSideCost p q z i*riseFloor p q z l) ∧
      ¬lossDiv p q i∣debtLCM p q l := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hv := rise_num_pos hp hq hi.1
  refine ⟨rise_residual_total hv (h.rise_earlier hi' hi.2.1) hc,?_⟩
  intro hd
  unfold RiseCollision at hc
  rw [rise_unit (loss_pos hp hi.1) hd] at hc
  exact Nat.not_le_of_gt hc (Nat.pos_of_dvd_of_pos (residual_dvd ..) hv)

end A211384Rounding
#print axioms A211384Rounding.rise_insert_lcm
#print axioms A211384Rounding.rise_insert_debt
#print axioms A211384Rounding.Peak.rise_collision
