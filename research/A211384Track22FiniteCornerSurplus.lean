import A211384Track22FiniteCornerRate

/-!
# A quantitative contribution after discounting all small prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_paid_surplus (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) (hd : 0<b)
    (hr : z≤r*z.totient) (ht : b^(2*z.log2-1)*c<requirement p q z) :
    ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧
      c<cornerCut p q z b (i,j)^cornerCost r z i j := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  apply corner_cost_surplus hz _ hr
  have he : 0<∏ u∈cornerPairs z,cornerCut p q z b u := by
    apply Finset.prod_pos
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := (corner_pairs_iff hz').mp hij
    have hv := Nat.dvd_trans (corner_new_raw hp' hq' hi.1 hj.1)
      (corner_raw_need hp' hq' hz' hi hj)
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (Nat.pos_of_dvd_of_pos hv (requirement_pos hp' hq' hz'))
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le ht
    (Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hd) he) (corner_cut_cap hp hq hz' ha hb b)))

theorem Peak.corner_cost_slots (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hr : z≤r*z.totient) (hl : 2^(10*b*(2*z.log2-1))*c≤slots p q z) :
    ∃ i j, CornerIndex z i ∧ CornerIndex z j ∧
      c<cornerCut p q z (Nat.lcmUpto b) (i,j)^cornerCost r z i j := by
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  apply corner_paid_surplus h.pair.left h.pair.right (by omega) ha hb (Nat.lcmUpto_pos b) hr
  rw [Nat.pow_mul] at hl
  have hw := Nat.le_trans (Nat.mul_le_mul_right c (Nat.pow_le_pow_left (tie_lcm_limit b) _)) hl
  exact Nat.lt_of_le_of_lt hw (corner_slot_limit h.pair.left.large h.pair.right.large (by omega))

end A211384Rounding
#print axioms A211384Rounding.corner_paid_surplus
#print axioms A211384Rounding.Peak.corner_cost_slots
