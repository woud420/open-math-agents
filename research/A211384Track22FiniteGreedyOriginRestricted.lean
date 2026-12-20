import A211384Track22FiniteGreedyOriginShort

/-!
# Each private multiplier pair exceeds the cost of one shortened chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originExpenses (p q z c : Nat) := c*(jointDepthCost p z*jointDepthCost q z)

theorem origin_exp_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) (hc : 0<c) :
    0<originExpenses p q z c :=
  Nat.mul_pos hc (Nat.mul_pos (joint_budget_pos hp hz) (joint_budget_pos hq hz))

theorem OriginFamily.above (h : OriginFamily p q z (originExpenses p q z c) k m l)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z) (ha : a (q*z)=modulus (q*z))
    (hg : JointScale p q z r b) (hk : Nat.lcmUpto b^(jointLimit z r+1)≤k)
    (hi : i∈l) :
    ∃ u v t w, CornerIndex z u ∧ CornerIndex z v ∧ OriginInside p q i u v ∧
    IsPrime t ∧ 0<w ∧ b<t^w ∧ t^w∣originJoint p q z
      (originBill p q z (originExpenses p q z c) i l) u v ∧ jointDepth z u v≤jointLimit z r := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  have hi' := ((prime_rows_iff hz').mp (h.rows hi)).1
  let d := originBill p q z (originExpenses p q z c) i l
  have hv : originExpenses p q z c∣d := Nat.dvd_mul_right ..
  obtain ⟨hj,h₁,h₂,hr,_,_,hb⟩ := hg
  have hm : ∀ u v, CornerIndex z u → CornerIndex z v → ¬cornerRaw p q z u v∣d →
      jointDepth z u v≤jointLimit z r := fun u v hu hv' hh=>joint_cap_depth hp hq hz hj h₁ h₂ hr
        hu hv' (fun hd=>hh (Nat.dvd_trans (show cornerRaw p q z u v∣originExpenses p q z c from hd) hv))
  have he : ¬∀ u v, CornerIndex z u → CornerIndex z v → OriginInside p q i u v →
      originJoint p q z d u v∣Nat.lcmUpto b := by
    intro he
    have hd := origin_inside_route_cap hp hq hz' ha hi' hm he
    have hh := (residual_spec (origin_foot_pos hp' hq' hz' hi'.1)).mpr hd
    exact Nat.not_lt_of_ge (le_trans (Nat.le_of_dvd (Nat.pow_pos (Nat.lcmUpto_pos _)) hh) hk)
      (h.bid_large hp' hq' hz' hi)
  push Not at he
  obtain ⟨u,v,hu,hv',hh,he⟩ := he
  obtain ⟨t,w,ht,hw,hw',hd⟩ := origin_prime (origin_joint_pos hp' hq' hu.1 hv'.1) he
  refine ⟨u,v,t,w,hu,hv',hh,ht,hw,hw',hd,hm u v hu hv' ?_⟩
  intro hraw
  have h₀ := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz' hu hv')
    (requirement_pos hp' hq' hz')
  have hn := Nat.dvd_trans hd (Nat.gcd_dvd_left ..)
  rw [rise_unit h₀ hraw] at hn
  have := Nat.eq_one_of_dvd_one hn
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_exp_pos
#print axioms A211384Rounding.OriginFamily.above
