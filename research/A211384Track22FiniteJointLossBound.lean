import A211384Track22FiniteJointLossComplete

/-!
# Paying for complementary prime rectangles while still extracting a common large prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointBill (z b c d : Nat) := ((Nat.lcmUpto b)^(2*z.log2-1))*(c*z^d*z^d)

theorem joint_bill_le (hz : 0<z) (hc : c≤u*z^m) :
    jointBill z b c d≤u*z^(m+d+d+20*b) := by
  have hg : (Nat.lcmUpto b)^(2*z.log2-1)≤z^(20*b) := by
    apply le_trans (Nat.pow_le_pow_left (tie_lcm_limit b) _)
    apply le_trans _ (Nat.pow_le_pow_left (Nat.log2_self_le hz.ne') _)
    rw [←Nat.pow_mul,←Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hi := Nat.mul_le_mul_left (10*b) (Nat.sub_le (2*z.log2) 1)
    exact le_trans hi (by rw [Nat.mul_comm z.log2, show 20*b=10*b*2 by omega,Nat.mul_assoc (10*b) 2])
  rw [jointBill,Nat.mul_comm,Nat.pow_add,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,
    ←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)) hg

theorem joint_fee_pos (hp : 0<p) (hq : 0<q) (hc : 0<c) :
    0<jointFee p q z k c d :=
  Nat.mul_pos (joint_charge_pos hp hq)
    (Nat.mul_pos (Nat.mul_pos hc (joint_weak_pos hp hq)) (joint_weak_pos hq hp))

theorem joint_fee_bound (h : Prior n) (hz : 1<z) (hn : z≤n)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1) (hk : k=202752)
    (he : 16*jointBill z b c d^4≤a (z-1)) :
    (2*((Nat.lcmUpto b)^(2*z.log2-1)*jointFee p q z k c d))^2≤a (z-1) := by
  let u := jointBase p q z c d
  have hh : u≤c*z^d*z^d := Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (joint_weak_limit (by omega))) (joint_weak_limit (by omega))
  have hg := joint_charge_square (p:=p) (q:=q) (b:=u) h hz hn hj hk
  have ht := le_trans hg (term_mono (show Nat.sqrt z≤z-1 by have := Nat.sqrt_lt_self hz;omega))
  have hx := Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left ((Nat.lcmUpto b)^(2*z.log2-1)) hh) 4)) he
  by_contra! hv
  have hw := Nat.pow_lt_pow_left hv (by decide : 2≠0)
  change a (z-1)^2< ((2*((Nat.lcmUpto b)^(2*z.log2-1)*(jointCharge p q z k u*u)))^2)^2 at hw
  rw [←Nat.pow_mul,Nat.mul_pow,Nat.mul_comm (jointCharge p q z k u),
    ←Nat.mul_assoc,Nat.mul_pow (_*u),←Nat.mul_assoc,Nat.pow_two (a _)] at hw
  exact Nat.not_lt_of_ge (Nat.mul_le_mul hx ht) hw

end A211384Rounding
#print axioms A211384Rounding.joint_bill_le
#print axioms A211384Rounding.joint_fee_pos
#print axioms A211384Rounding.joint_fee_bound
