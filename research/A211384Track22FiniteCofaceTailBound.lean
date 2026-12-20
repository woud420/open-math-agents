import A211384Track22FiniteCofaceTailDebt

/-!
# The residual common denominator exceeds a square root after explicit charges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tail_debt_bound (h : Peak p q z) (hz : 27≤z)
    (hh : a (z-1)<2*(slots p q z+1))
    (hc : ¬Nat.Prime z) (hb : 0<b) (hd : 0<d) :
    a (z-1)<(2*jointTagBill z b d*tailDebt p q z b d)^2 := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  have hr := requirement_pos hp' hq' (by omega : 0<z)
  have hs' := tail_debt_pos (b:=b) (d:=d) hp' hq' (by omega : 0<z)
  have hv : 0<jointTagBill z b d := Nat.mul_pos (Nat.mul_pos hd (Nat.pow_pos (n:=z.log2+1) hb))
    (Nat.pow_pos (n:=z.log2) hb)
  have hu : requirement p q z∣jointTagBill z b d*tailDebt p q z b d*
      (tailPay p z 4*tailPay q z 4) := by
    rw [Nat.mul_comm (jointTagBill ..),Nat.mul_assoc,Nat.mul_comm (jointTagBill ..)]
    exact (residual_spec hr).mp (Nat.dvd_refl _)
  have hy := lt_of_lt_of_le hh (Nat.mul_le_mul_left _
    (corner_slot_limit hp.large hq.large (by omega : 0<z)))
  have hm := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hv hs')
    (Nat.mul_pos (tail_pay_pos hp') (tail_pay_pos hq'))) hu
  have hi := h.before.tail_pay hp hz hn hc 4
  have hj := h.before.tail_pay hq hz hn hc 4
  have he := lt_of_lt_of_le hy (Nat.mul_le_mul_left 2 hm)
  rw [Nat.mul_comm (jointTagBill .. * _)] at he
  rw [Nat.mul_assoc, Nat.mul_pow]
  exact joint_cancel hi hj he

end A211384Rounding
#print axioms A211384Rounding.Peak.tail_debt_bound
