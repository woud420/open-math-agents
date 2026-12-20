import A211384Track22FiniteJointLossSurplus

/-!
# Split the surplus among the denominator and the two greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointPortion (n x : Nat) := (n-1)/(4*x)

theorem joint_portion_le (x n : Nat) : 4*(x*jointPortion n x)≤n-1 := by
  rw [←Nat.mul_assoc,Nat.mul_comm (4*x)]
  exact Nat.div_mul_le_self ..

theorem joint_portion_ge (hx : 0<x) (hn : 0<n) :
    n≤4*x*(jointPortion n x+1) := by
  have he := Nat.mod_add_div (n-1) (4*x)
  have hh := Nat.mod_lt (n-1) (by omega : 0<4*x)
  rw [jointPortion,Nat.mul_succ]
  omega

theorem joint_slope_room {a₀ : Nat} (ha : 0<a₀) (ht : IsPrime t) (hn : 0<n)
    (he : a₀.factorization t+k*b+d*w+n≤x) :
    (a₀*t^((n-1)/2)).factorization t+
      k*(b+jointPortion n k)+d*(w+jointPortion n d)<x := by
  have hu := joint_portion_le k n
  have hv := joint_portion_le d n
  rw [joint_value_mul ha (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)),
    Nat.factorization_pow_self (prime_iff.mp ht),Nat.mul_add k,Nat.mul_add d]
  omega

theorem joint_surplus_min (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hc : 0<c)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (ht : IsPrime t) (hn : 0<n) (he : t^n∣jointSurplus p q z k b w c u) :
    let D := jointTax p q z c u 811008*jointDepthCost p z*t^((n-1)/2)
    let B := jointExp t b+jointPortion n (jointLimit z k+1)
    let W := jointExp t w+jointPortion n z.log2
    ∃ i j, JointSlope p q z (jointLimit z k) B W D t i j ∧
      ∀ x y, x+y< i+j → ¬JointSlope p q z (jointLimit z k) B W D t x y := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  exact joint_value_min hp hq hz ht ha hb (joint_slope_room
    (Nat.mul_pos (joint_tax_pos hp' hq' hc) (joint_budget_pos hp' hz)) ht hn
    (joint_surplus_factor (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hz hc ht hn he))

end A211384Rounding
#print axioms A211384Rounding.joint_portion_le
#print axioms A211384Rounding.joint_portion_ge
#print axioms A211384Rounding.joint_slope_room
#print axioms A211384Rounding.joint_surplus_min
