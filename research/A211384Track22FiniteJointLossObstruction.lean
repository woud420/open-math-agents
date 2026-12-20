import A211384Track22FiniteJointLossPaymentHigh

/-!
# The bounded main side with unrestricted opposite side and a superlogarithmic power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointObstruction (p q z k b w c u v : Nat) :=
  ∃ i j t x y e, IsPrime t ∧ 0<x ∧ 0<y ∧ b<t^x ∧ w<t^y ∧
    jointHigh z<t^(e+1) ∧
    t^(4*e+(x+y-1))∣residual (cornerRaw p q z i j) c ∧
    t^(4*e+(x+y-1))∣residual (requirement p q z) c ∧
    CornerSupply p z b (t^x) i ∧ CornerSupply q z w (t^y) j ∧
    jointLength (z/i)≤jointLimit z k ∧
    (p≠q → ¬p*i∣q*j ∧ ¬q*j∣p*i) ∧
    (Nat.lcm i j=z ∨ (Nat.lcm i j<z ∧
      t^(4*e+(x+y-1))∣residual (lossDiv p q (Nat.lcm i j)) c)) ∧
    JointMarked p q z c u v (t^(4*e+(x+y-1))) i j ∧
    JointPrincipal p q z i j t e (x+y-1)

theorem Peak.joint_obstruction (h : Peak p q z) (hs : SmallFour z)
    (hc : 0<c) (he : JointEnvelope p q z k b w (jointPay z c) u v) :
    JointObstruction p q z k b w c u v := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hr := requirement_pos hp hq hz
  obtain ⟨i,j,t,x,y,ht,hx,hy,h₁,h₂,_,hd,hg,hi,hj,hm,hn,hl,hu⟩ := he
  have hh := Nat.pos_of_dvd_of_pos (corner_raw_need hp hq hz hi.1 hj.1) hr
  have hw : 0<x+y-1 := by omega
  refine ⟨i,j,t,x,y,jointExp t (jointHigh z),ht,hx,hy,h₁,h₂,joint_exp_lt ht _,
    joint_power_paid hh hc ht hd hw,joint_power_paid hr hc ht hg hw,hi,hj,hm,hn,?_,
    joint_paid_marked hp hq hi.1 hj.1 hc ht hw hu,
    h.joint_principal hs hi.1 hj.1 hi.2.2.1 hw hc ht hd⟩
  rcases hl with hl|⟨hl,hv⟩
  · exact .inl hl
  exact .inr ⟨hl,joint_power_paid (loss_pos hp (Nat.lcm_pos hi.1.1 hj.1.1)) hc ht hv hw⟩

theorem Peak.joint_unlimited (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hg : JointScale p p z k b)
    (hj : 12≤Nat.log 2 (Nat.log 2 (Nat.sqrt z))+1)
    (hc : 0<c) (ht : (c*z^u*z^u)^32≤a (z-1)) :
    JointObstruction p q z k b (jointOther z) c u 405504 := by
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  apply h.joint_obstruction (h.high_slot (by omega) hs hf hh).2.1 hc
  apply h.joint_envelope hz hs hf hh hg (joint_pay_pos hc)
  exact h.before.joint_tax_le h.base hn hj rfl (h.before.joint_pay_cost hn h.base hg.1 ht)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_obstruction
#print axioms A211384Rounding.Peak.joint_unlimited
