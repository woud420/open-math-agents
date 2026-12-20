import A211384Track22FiniteGreedyOriginUnique

/-!
# No hypotheses on the earlier quotient denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originTriFee (b z : Nat) := (Nat.lcmUpto b^3)^(2*z.log2-1)

theorem origin_tri_power (hu : 0<u) (he : ¬u∣Nat.lcmUpto b^3) :
    ∃ t n, IsPrime t ∧ b<t^(n+1) ∧ t^(n+(n+(n+1)))∣u := by
  obtain ⟨t,k,ht,hk,hd,hv⟩ := corner_factor hu (Nat.pow_pos (Nat.lcmUpto_pos _)) he
  let n := (k-1)/3
  have he : b<t^(n+1) := by
    by_contra! hh
    have hi := pow_dvd_pow_of_dvd (tie_lcm_dvd (Nat.pow_pos
      (Nat.zero_lt_of_lt ht.large)) hh) 3
    rw [←Nat.pow_mul] at hi
    exact hv (Nat.dvd_trans (Nat.pow_dvd_pow _ (by unfold n;omega)) hi)
  exact ⟨t,n,ht,he,Nat.dvd_trans (Nat.pow_dvd_pow _ (by unfold n;omega)) hd⟩

theorem Peak.origin_tri_source (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (he : originTriFee b z<lossDiv p q z) :
    ∃ i j t n, CornerIndex z i ∧ CornerIndex z j ∧ IsPrime t ∧ b<t^(n+1) ∧
      t^(n+(n+(n+1)))∣originJoint p q z (originPaid p q z) i j := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  obtain ⟨_,ha,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  by_contra! hn
  have hh := origin_joint_cap (b:=Nat.lcmUpto b^3) (d:=originPaid p q z)
    h.pair.left h.pair.right (by omega) ha hc fun i j hi hj=>by
      by_contra! he
      obtain ⟨t,n,ht,hh,hv⟩ := origin_tri_power
        (origin_joint_pos hp hq hi.1 hj.1) he
      exact hn i j t n hi hj ht hh hv
  rw [←h.origin_paid.2.2] at hh
  exact Nat.not_le_of_gt he (Nat.le_of_dvd (Nat.pow_pos (Nat.pow_pos (Nat.lcmUpto_pos _)))
    (Nat.dvd_of_mul_dvd_mul_right h.origin_paid.1 hh))

end A211384Rounding
#print axioms A211384Rounding.origin_tri_power
#print axioms A211384Rounding.Peak.origin_tri_source
