import A211384Track22FiniteJointLossSavings
import A211384Track22FiniteCornerFour

/-!
# Shared prime powers growing at log z times log log z for bounded sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_surge_room {y l : Nat} (ha : l^4≤y) (hb : b^4≤y)
    (hc : c^4≤y) (hd : d^4≤y) : l*(b*(c*d))≤y := by
  by_contra! he
  have hg := Nat.pow_lt_pow_left he (by decide : 4≠0)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at hg
  have hh := Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc hd))
  exact Nat.not_lt_of_ge (le_trans hh (by exact Nat.le_of_eq (by ring))) hg

def JointScale (p q z k b : Nat) :=
  72≤jointBits z ∧ 2*p+1≤2^k ∧ 2*q+1≤2^k ∧ 0<k ∧ 8*k≤2^(jointBits z/8) ∧
  200000000*k*b≤jointLog z*jointBits z ∧ 3≤b

theorem Peak.joint_surge (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hg : JointScale p q z k b) (hc : 0<c) (ht : c^4≤a (z-1)) :
    ∃ i j t n, CornerIndex z i ∧ CornerIndex z j ∧ IsPrime t ∧ 0<n ∧ b<t^n ∧
      t^n∣originJoint p q z c i j ∧ t^n∣residual (requirement p q z) c ∧
      CornerSupply p z b (t^n) i ∧ CornerSupply q z b (t^n) j ∧
      jointDepth z i j≤jointLimit z k := by
  obtain ⟨hj,h₁,h₂,hk,h₃,h₄,hb⟩ := hg
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hq')
  have hv := (h.high_slot (by omega) hs hf hh).2.1
  have he := h.before.joint_savings h.base hn hj hk (by omega) h₄
  have hu := joint_surge_room he ht
    (h.before.joint_budget hp (corner_four_lift hv _) h.base hn h₁ h₃)
    (h.before.joint_budget hq (corner_four_lift hv _) h.base hn h₂ h₃)
  let d := c*(jointDepthCost p z*jointDepthCost q z)
  have hd : 0<d := Nat.mul_pos hc (Nat.mul_pos
    (joint_budget_pos hp' (by omega)) (joint_budget_pos hq' (by omega)))
  have hm : ∀ i j, CornerIndex z i → CornerIndex z j →
      ¬cornerRaw p q z i j∣d → jointDepth z i j≤jointLimit z k :=
    fun _ _=>joint_cap_depth hp hq h.base hj h₁ h₂ hk
  have h₅ : ¬∀ i j, CornerIndex z i → CornerIndex z j →
      originJoint p q z d i j∣Nat.lcmUpto b := by
    intro ho
    obtain ⟨_,hl,hr⟩ := h.step_resets (by omega) (by omega) hs hf
    have hw := joint_route_cap hp hq (by omega) hl hr ho hm
    have hg := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (Nat.lcmUpto_pos _)) hd) hw
    have hx := le_trans (corner_slot_limit hp.large hq.large (by omega)) hg
    rw [Nat.mul_assoc 2] at hu
    exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left 2 hx) hu) hh
  push Not at h₅
  obtain ⟨i,j,hi,hj,h₆⟩ := h₅
  obtain ⟨t,n,ht',hn',hw,ho⟩ := origin_prime (origin_joint_pos hp' hq' hi.1 hj.1) h₆
  have hz' : 0<z := by omega
  have hr := corner_raw_need hp' hq' hz' hi hj
  have hx := Nat.pos_of_dvd_of_pos hr (requirement_pos hp' hq' hz')
  have hb' := Nat.dvd_trans ho (Nat.gcd_dvd_left ..)
  have hj' := Nat.dvd_trans ho (Nat.gcd_dvd_right ..)
  have ha := Nat.dvd_trans hb' (corner_restrict hx hx (Nat.dvd_refl _) (Nat.dvd_mul_right ..))
  have hg := Nat.dvd_trans hj' (corner_charge hp' hq' hi.1 hj.1)
  have hl := Nat.dvd_trans hb' (residual_dvd ..)
  refine ⟨i,j,t,n,hi,hj,ht',hn',hw,Nat.dvd_gcd ha hj',Nat.dvd_trans ha
    (corner_restrict hx (requirement_pos hp' hq' hz') hr (Nat.dvd_refl _)),
    corner_supply hp hq hz' hi hj hb hw hl (Nat.dvd_trans hg (Nat.gcd_dvd_left ..)),
    corner_supply hq hp hz' hj hi hb hw (by rwa [corner_link_swap]) (Nat.dvd_trans hg
      (Nat.gcd_dvd_right ..)),hm _ _ hi hj fun hd=>?_⟩
  have hv := Nat.eq_one_of_dvd_one (Nat.dvd_trans hb'
    ((residual_spec hx).mpr (by rw [Nat.one_mul];exact hd)))
  omega

end A211384Rounding
#print axioms A211384Rounding.joint_surge_room
#print axioms A211384Rounding.Peak.joint_surge
