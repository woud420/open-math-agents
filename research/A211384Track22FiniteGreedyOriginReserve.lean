import A211384Track22FiniteGreedyOriginEqual

/-!
# A bound using only the number of unused multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originRoom (p q z : Nat) := slots p q z+1-multiplier (p*q*z)
def originPaid (p q z : Nat) := Nat.gcd (requirement p q z) (multiplier (p*q*z))

theorem Peak.origin_room (h : Peak p q z) :
    0<originRoom p q z ∧ slots p q z<originRoom p q z*lossDiv p q z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have he := (corner_num_slots h.pair.left.large h.pair.right.large hz).1
  have hn := h.corner_num_lower
  have hr := h.origin_slack.2
  have hh := h.origin_slack.1
  have hd := Nat.le_of_dvd hh (Nat.gcd_dvd_right (requirement p q z) (originSlack p q z))
  have ht := Nat.mul_le_mul_left (lossDiv p q z) (le_trans hd hr)
  rw [←h.origin_slack_exact,residual_mul,h.origin_slack_exact,
    ←Nat.mul_assoc,Nat.mul_comm (lossDiv ..)] at ht
  have hl := Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le he ht)
  exact ⟨Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hl),hl⟩

theorem Peak.origin_paid (h : Peak p q z) :
    0<originPaid p q z ∧ residual (requirement p q z) (originPaid p q z)=lossDiv p q z ∧
      lossDiv p q z*originPaid p q z=requirement p q z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  rw [need_greedy hp hq hz,originPaid]
  refine ⟨Nat.gcd_pos_of_pos_left _ (requirement_pos hp hq hz),?_,residual_mul ..⟩
  rw [residual,Nat.gcd_eq_right (Nat.gcd_dvd_left ..)]
  rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_room
#print axioms A211384Rounding.Peak.origin_paid
