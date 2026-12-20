import A211384Track22FiniteGreedyOriginRoom

/-!
# The reduced corner test with arbitrary absolute cost
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_normalized (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hb : 3≤b) (hc : 0<c)
    (hr : c*(slots p q z+1)≤requirement p q z*u)
    (he : 16*jointBill z b u d^4≤a (z-1)) :
    JointSupply p q z 202752 b c d := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  have hv := (h.high_slot (by omega) hs hf hh).2.1
  have hr' := origin_room_charge (p:=p) (q:=q) h.before h.base hn hj he c
  by_contra! ht
  obtain ⟨_,hl,hm⟩ := h.step_resets (by omega) (by omega) hs hf
  have hg := origin_joint_cap (b:=Nat.lcmUpto b) (d:=jointCost p q z 202752 c d)
    hp hq (by omega) hl hm fun _ _ hi hj=>of_not_not <|
      fun hx=>ht (joint_supply hp hq h.base hb hi hj hx)
  have hu : 0<(Nat.lcmUpto b)^(2*z.log2-1)*jointCost p q z 202752 c d :=
    Nat.mul_pos (Nat.pow_pos (Nat.lcmUpto_pos _))
      (Nat.mul_pos (joint_fee_pos hp' hq' hc) (Nat.mul_pos (joint_far_pos hp') (joint_far_pos hq')))
  rw [jointCost,origin_fee_paid] at hg hu
  have hx := origin_room_cost (requirement_pos hp' hq' (by omega)) hr hg hu
  exact Nat.not_lt_of_ge hr' (origin_two_cost
    (h.before.joint_far hp hz hn hv) (h.before.joint_far hq hz hn hv)
    (lt_of_lt_of_le hh (Nat.mul_le_mul_left _ hx)))

theorem Peak.origin_unused (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hb : 3≤b) (he : 16*jointBill z b (originRoom p q z) d^4≤a (z-1)) :
    JointSupply p q z 202752 b (originPaid p q z) d := by
  apply h.origin_normalized hz hs hf hh hj hb h.origin_paid.1 _ he
  rw [←h.origin_paid.2.2,Nat.mul_comm (lossDiv ..),Nat.mul_assoc,Nat.mul_comm (lossDiv ..)]
  exact Nat.mul_le_mul_left _ h.origin_room.2

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_normalized
#print axioms A211384Rounding.Peak.origin_unused
