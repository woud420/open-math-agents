import A211384Track22FiniteCofaceMirrorDebt

/-!
# A common multiplier charge independent of the number of other rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def mirrorToll (p z r : Nat) :=
  G p r (p*(z/r))^2*(originDebtQ r (p*(p*(z/r)))*originDebtQ p z)

theorem mirror_toll_pos (hp : 0<p) (hr : r∈tailFront p z) :
    0<mirrorToll p z r := by
  have hx := joint_index (Finset.mem_filter.mp hr).1
  have hv := Nat.mul_pos hp hx.1
  have hr' := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).1.pos
  exact Nat.mul_pos (Nat.pow_pos (Nat.gcd_pos_of_pos_left _ (q_pos hp hv)))
    (Nat.mul_pos (origin_debt_q_pos hr' (Nat.mul_pos hp hv))
      (origin_debt_q_pos hp (Nat.zero_lt_of_lt hx.2.1)))

theorem mirror_toll_route (hp : IsPrime p) (hl : l⊆tailFront p z) (hr : r∈l) :
    mirrorRefund p z r l∣mirrorLayer p z r l*mirrorToll p z r := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hi := (joint_index (Finset.mem_filter.mp (hl hr)).1).1
  have hr' := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (hl hr)).1).1.pos
  have hz := Nat.zero_lt_of_lt (joint_index (Finset.mem_filter.mp (hl hr)).1).2.1
  have hu := Nat.mul_pos (mirror_layer_pos hp' hl hr)
    (Nat.mul_pos (origin_debt_q_pos hr' (Nat.mul_pos hp' (Nat.mul_pos hp' hi)))
      (origin_debt_q_pos hp' hz))
  rw [mirrorToll,Nat.mul_left_comm]
  apply mirror_refund_bound hp hl hr hu
  intro s hs hn
  exact Nat.dvd_trans (mirror_debt_bill hp (hl hr) (hl hs) hn.symm)
    (Nat.mul_dvd_mul_right (Finset.dvd_lcm (f:=fun s=>riseNum p p
      (Nat.gcd (z/r) (z/s))) (Finset.mem_erase.mpr ⟨hn,hs⟩)) _)

theorem MirrorTrace.toll (h : MirrorTrace p z d l) (hp : IsPrime p) (hr : r∈l) :
    tailWeight z r<mirrorLayer p z r l*mirrorToll p z r := by
  have hp' := Nat.zero_lt_of_lt hp.large
  exact lt_of_lt_of_le (h.2.2.2 r hr).2.2.1
    (Nat.le_of_dvd (Nat.mul_pos (mirror_layer_pos hp' h.2.1 hr) (mirror_toll_pos hp' (h.2.1 hr)))
      (mirror_toll_route hp h.2.1 hr))

end A211384Rounding
#print axioms A211384Rounding.mirror_toll_pos
#print axioms A211384Rounding.mirror_toll_route
#print axioms A211384Rounding.MirrorTrace.toll
