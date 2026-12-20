import A211384Track22FiniteGreedyOriginDeficit

/-!
# The unused remainder and the top multiplier cancel the same part
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_slack_exact (h : Peak p q z) :
    residual (requirement p q z) (originSlack p q z)=lossDiv p q z := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  refine Nat.dvd_antisymm (origin_slack_dvd hp hq hz) ?_
  rw [need_greedy hp hq hz]
  have hu : (requirement p q z).Coprime (cornerNum p q z) := by
    rw [requirement,cornerNum,residual,residual,Nat.gcd_comm (a z*modulus (p*q*z))]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _
      (Nat.mul_pos (positive (Nat.mul_pos hp hz)) (positive (Nat.mul_pos hq hz))))
  have hv : Nat.gcd (requirement p q z) (originSlack p q z)∣multiplier (p*q*z) := by
    apply (hu.coprime_dvd_left (Nat.gcd_dvd_left ..)).dvd_of_dvd_mul_right
    have he := Nat.dvd_sub (Nat.gcd_dvd_left (requirement p q z) (originSlack p q z))
      (Nat.gcd_dvd_right ..)
    rwa [originSlack,Nat.sub_sub_self (Nat.le_of_lt h.corner_num_lower)] at he
  rw [residual_spec (requirement_pos hp hq hz)]
  exact Nat.dvd_trans (dvd_of_eq (residual_mul _ (originSlack p q z)).symm)
    (Nat.mul_dvd_mul_left _ hv)

theorem Peak.origin_reserve (h : Peak p q z)
    (hj : slots p q z+1≤multiplier (p*q*z)+u) :
    originSlack p q z≤u*cornerNum p q z := by
  exact le_trans h.origin_slack.2 (Nat.mul_le_mul_right _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_slack_exact
#print axioms A211384Rounding.Peak.origin_reserve
