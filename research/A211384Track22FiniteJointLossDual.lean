import A211384Track22FiniteJointLossSelect

/-!
# A large power at one multiplier and a prescribed power at its partner
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointDual (p q z k b w c : Nat) :=
  ∃ i j t x y, IsPrime t ∧ 0<x ∧ 0<y ∧ b<t^x ∧ w<t^y ∧
    t^(x+y-1)∣residual (cornerRaw p q z i j) c ∧
    t^(x+y-1)∣residual (requirement p q z) c ∧
    CornerSupply p z b (t^x) i ∧ CornerSupply q z w (t^y) j ∧
    jointLength (z/i)≤jointLimit z k ∧
    (p≠q → ¬p*i∣q*j ∧ ¬q*j∣p*i) ∧
    (Nat.lcm i j=z ∨ (Nat.lcm i j<z ∧ t^(x+y-1)∣residual (lossDiv p q (Nat.lcm i j)) c))

theorem joint_dual (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hg : JointScale p p z k b) (hw : 3≤w) (hc : 0<c)
    (he : c*jointDepthCost p z*(Nat.lcmUpto b)^(jointLimit z k+1)*
      (Nat.lcmUpto w)^z.log2<requirement p q z) :
    JointDual p q z k b w c := by
  obtain ⟨hh,hp₁,_,hk,_,_,hb₁⟩ := hg
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt hz
  have hd := Nat.mul_pos hc (joint_budget_pos hp' hz')
  obtain ⟨i,j,t,ht,h,hm⟩ := joint_select hp hq hz' ha hb hd he
  have hi := h.1
  have hj := h.2.1
  have hx := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz' hi hj)
    (requirement_pos hp' hq' hz')
  have hl := joint_one_depth hp hq hz hh hp₁ hk hi hj
    (joint_value_block hx hd (t:=t) (by have := h.2.2;omega))
  have hn := joint_value_large hx hd ht (h.amount hl)
  obtain ⟨hr,hs,hy⟩ := joint_gross hp' hq' hz' hi hj (Nat.dvd_mul_right ..) hn
  let x := jointExp t b+1
  let y := jointExp t w+1
  have hxy : x+y-1=jointExp t b+jointExp t w+1 := by unfold x y;omega
  rw [←hxy] at hr hs hy
  have ho := Nat.dvd_trans hr (residual_dvd ..)
  have hr₁ := Nat.dvd_trans (Nat.pow_dvd_pow t (by unfold x y;omega : x≤x+y-1)) ho
  have hr₂ := Nat.dvd_trans (Nat.pow_dvd_pow t (by unfold x y;omega : y≤x+y-1)) ho
  exact ⟨i,j,t,x,y,ht,by unfold x;omega,by unfold y;omega,joint_exp_lt ht b,joint_exp_lt ht w,
    hr,hs,corner_supply hp hq hz' hi hj hb₁ (joint_exp_lt ht b) hr₁ (h.left hp hq ht hl hm),
    corner_supply hq hp hz' hj hi hw (joint_exp_lt ht w) (by rwa [corner_link_swap])
      (h.right hp hq ht hm),hl,fun ha=>corner_link_sep hp hq hz' ha hi.1 hj.1 hi.2.2 hj.2.2
      (by have := joint_exp_lt ht b;unfold x;omega : 1<t^x) hr₁,hy⟩

theorem Peak.joint_dual (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hg : JointScale p p z k b) (hw : 3≤w) (hc : 0<c) (ht : c^4≤a (z-1))
    (hu : ((Nat.lcmUpto w)^z.log2)^4≤a (z-1)) :
    JointDual p q z k b w c := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt hp.large)
    (Nat.zero_lt_of_lt hq.large))
  have hv := (h.high_slot (by omega) hs hf hh).2.1
  obtain ⟨_,hl,hr⟩ := h.step_resets (by omega) (by omega) hs hf
  apply A211384Rounding.joint_dual hp hq h.base hl hr hg hw hc
  obtain ⟨hj,h₁,_,hk,h₂,h₃,hb⟩ := hg
  have he := h.before.joint_savings h.base hn hj hk (by omega) h₃
  have hy := joint_surge_room he ht
    (h.before.joint_budget hp (corner_four_lift hv _) h.base hn h₁ h₂) hu
  apply lt_of_lt_of_le _ (corner_slot_limit hp.large hq.large (by omega : 0<z))
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  exact lt_of_le_of_lt (le_trans (le_of_eq (by ac_rfl)) hy) hh

end A211384Rounding
#print axioms A211384Rounding.joint_dual
#print axioms A211384Rounding.Peak.joint_dual
