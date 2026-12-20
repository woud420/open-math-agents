import A211384Track22FiniteCofaceTailSplit
import A211384Track22CofaceTailIntersect

/-!
# The remaining denominator and both one-sided covers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tailFront (p z : Nat) := rungFront p z (tailCut p z 4+1)

def tailSide (p q z b : Nat) :=
  residual (requirement p q z) (tailPay p z 4*b^z.log2)

def tailBill (p q z b d : Nat) :=
  tailPay p z 4*tailPay q z 4*jointTagBill z b d

def tailDebt (p q z b d : Nat) := residual (requirement p q z) (tailBill p q z b d)

theorem tail_side_cover (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (b : Nat) :
    tailSide p q z b∣(tailFront p z).lcm (jointTag p q z b 1) := by
  have hr := requirement_pos (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hq.large) hz
  have hh := tail_split hp hq hz ha b 1 4
  rw [Nat.one_mul] at hh
  rw [tailSide, Nat.mul_comm, residual_cancel hr]
  exact (residual_spec (Nat.pos_of_dvd_of_pos (residual_dvd ..) hr)).mpr hh

theorem tail_debt_swap (p q z b d : Nat) : tailDebt p q z b d=tailDebt q p z b d := by
  unfold tailDebt tailBill
  rw [need_symm p q,Nat.mul_comm (tailPay p z 4)]

theorem tail_debt_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) : 0<tailDebt p q z b d :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (requirement_pos hp hq hz)

theorem tail_debt_side (hp : 0<p) (hq : 0<q) (hz : 0<z) :
    tailDebt p q z b d ∣ tailSide p q z b := by
  have hr := requirement_pos hp hq hz
  apply corner_restrict hr hr (Nat.dvd_refl _)
  exact Nat.mul_dvd_mul (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)

end A211384Rounding
#print axioms A211384Rounding.tail_side_cover
#print axioms A211384Rounding.tail_debt_swap
#print axioms A211384Rounding.tail_debt_pos
#print axioms A211384Rounding.tail_debt_side
