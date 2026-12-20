import A211384Track22FiniteJointLossGrowing

/-!
# The actual surplus after all short-chain and small-cell payments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointFund (p q z k b w c u : Nat) :=
  jointTax p q z c u 811008*jointDepthCost p z*
    (Nat.lcmUpto b)^(jointLimit z k+1)*(Nat.lcmUpto w)^z.log2

def jointSurplus (p q z k b w c u : Nat) :=
  residual (requirement p q z) (jointFund p q z k b w c u)

theorem joint_fund_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) (hc : 0<c) :
    0<jointFund p q z k b w c u :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (joint_tax_pos hp hq hc)
    (joint_budget_pos hp hz)) (Nat.pow_pos (Nat.lcmUpto_pos _))) (Nat.pow_pos (Nat.lcmUpto_pos _))

theorem joint_surplus_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    0<jointSurplus p q z k b w c u :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (requirement_pos hp hq hz)

theorem joint_surplus_factor (hp : 0<p) (hq : 0<q) (hz : 0<z) (hc : 0<c)
    (ht : IsPrime t) (hn : 0<n) (he : t^n∣jointSurplus p q z k b w c u) :
    (jointTax p q z c u 811008*jointDepthCost p z).factorization t+
      (jointLimit z k+1)*jointExp t b+z.log2*jointExp t w+n≤
      (requirement p q z).factorization t := by
  have hh := ((prime_iff.mp ht).pow_dvd_iff_le_factorization
    (joint_surplus_pos hp hq hz).ne').mp he
  have hd := Nat.mul_pos (joint_tax_pos (z:=z) (u:=u) (v:=811008) hp hq hc)
    (joint_budget_pos hp hz)
  rw [jointSurplus,joint_value_residual (requirement_pos hp hq hz) (joint_fund_pos hp hq hz hc),
    jointFund,joint_value_mul (Nat.mul_pos hd (Nat.pow_pos (Nat.lcmUpto_pos _)))
      (Nat.pow_pos (Nat.lcmUpto_pos _)),joint_value_mul hd (Nat.pow_pos (Nat.lcmUpto_pos _)),
    joint_value_pow,joint_value_pow] at hh
  unfold jointExp
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_fund_pos
#print axioms A211384Rounding.joint_surplus_pos
#print axioms A211384Rounding.joint_surplus_factor
