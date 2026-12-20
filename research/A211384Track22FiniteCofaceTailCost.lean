import A211384Track22FiniteCofaceTailBound

/-!
# Charge each side for the opposite distant product before choosing witnesses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tailCost (q z b d : Nat) := tailPay q z 4*jointTagBase z b d

def tailRow (p q z b d : Nat) := jointTag p q z b (tailCost q z b d)

theorem tail_cost_pos (hq : 0<q) (hb : 0<b) (hd : 0<d) :
    0<tailCost q z b d :=
  Nat.mul_pos (tail_pay_pos hq) (Nat.mul_pos hd (Nat.pow_pos hb))

theorem tail_bill_pos (hp : 0<p) (hq : 0<q) (hb : 0<b) (hd : 0<d) :
    0<tailBill p q z b d :=
  Nat.mul_pos (Nat.mul_pos (tail_pay_pos hp) (tail_pay_pos hq))
    (Nat.mul_pos (Nat.mul_pos hd (Nat.pow_pos hb)) (Nat.pow_pos hb))

theorem tail_bill_pair (hp : 0<p) (hq : 0<q) (hb : 0<b) (hd : 0<d) (t : Nat) :
    (tailCost p z b d).factorization t+(tailCost q z b d).factorization t =
    (tailBill p q z b d).factorization t+d.factorization t+b.factorization t := by
  have hi := tail_pay_pos (z:=z) (m:=4) hp
  have hj := tail_pay_pos (z:=z) (m:=4) hq
  have hv := Nat.mul_pos hd (Nat.pow_pos (n:=z.log2+1) hb)
  rw [tailCost,tailCost,tailBill,jointTagBill,jointTagBase,joint_value_mul hi hv,
    joint_value_mul hj hv,joint_value_mul (Nat.mul_pos hi hj) (Nat.mul_pos hv (Nat.pow_pos hb)),
    joint_value_mul hi hj,joint_value_mul hv (Nat.pow_pos hb),joint_value_mul hd (Nat.pow_pos hb),
    joint_value_pow,joint_value_pow,Nat.add_mul,Nat.one_mul]
  omega

theorem tail_row_cover (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (b d : Nat) :
    tailDebt p q z b d∣(tailFront p z).lcm (tailRow p q z b d) := by
  have hr := requirement_pos (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hz
  have hh := tail_split hp hq hz ha b (tailCost q z b d) 4
  have he : tailBill p q z b d=tailCost q z b d*b^z.log2*tailPay p z 4 := by
    unfold tailBill tailCost jointTagBill
    ac_rfl
  rw [tailDebt,he,residual_cancel hr]
  exact (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) hr)).mpr hh

end A211384Rounding
#print axioms A211384Rounding.tail_cost_pos
#print axioms A211384Rounding.tail_bill_pos
#print axioms A211384Rounding.tail_bill_pair
#print axioms A211384Rounding.tail_row_cover
