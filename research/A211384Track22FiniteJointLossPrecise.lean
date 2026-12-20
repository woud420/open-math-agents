import A211384Track22FiniteJointLossAllocation

/-!
# Explicit shares of each individual surplus exponent at the shifted comparisons
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointSaved (z k b t n : Nat) :=
  4*jointExp t (jointTall z)+jointPart z k b (jointOther z) t n

def JointExact (p q z k b c u t n : Nat) :=
  let w := jointOther z
  let x := jointLeft z k b t n
  let y := jointRight z w t n
  let d := jointSaved z k b t n
  let e := (d-1)/4
  ∃ i j, IsPrime t ∧ 0<n ∧ b<t^x ∧ w<t^y ∧ jointTall z<t^(e+1) ∧
    n≤4*(jointLimit z k+1)*x ∧ n≤4*z.log2*y ∧ n≤2*d ∧ n≤8*(e+1) ∧
    CornerSupply p z b (t^x) i ∧ CornerSupply q z w (t^y) j ∧
    jointLength (z/i)≤jointLimit z k ∧
    t^d∣residual (cornerRaw p q z i j) c ∧ t^d∣residual (requirement p q z) c ∧
    (Nat.lcm i j=z ∨ (Nat.lcm i j<z ∧ t^d∣residual (lossDiv p q (Nat.lcm i j)) c)) ∧
    JointMarked p q z c u 811008 (t^d) i j ∧ JointPrincipal p q z i j t e 1

theorem Peak.joint_exact (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hg : JointScale p p z k b)
    (hc : 0<c) (ht : IsPrime t) (hn : 0<n) (he : t^n∣jointPaidFund p q z k b c u) :
    JointExact p q z k b c u t n := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨_,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  obtain ⟨i,j,hi,hj,hl,hd⟩ := joint_allocation hp hq h.base ha hb hg (joint_other h.base hg.1).1
    (joint_new_pos hc) ht hn he
  have hx := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz' hi.1 hj.1)
    (requirement_pos hp' hq' hz')
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := joint_part_size h.base ht hn b (jointOther z) k
  have h₆ : 0<jointPart z k b (jointOther z) t n := by omega
  have hm := joint_marked hp' hq' hi.1 hj.1 (Nat.one_lt_pow h₆.ne' ht.large) hd
  have hr := Nat.dvd_trans hd (corner_restrict hx hx (Nat.dvd_refl _)
    (show jointNewPay z c∣jointTax p q z (jointNewPay z c) u 811008 from Nat.dvd_mul_right ..))
  rw [jointNewPay,Nat.mul_comm _ c] at hm hr
  have hv := Nat.pow_pos (Nat.lcmUpto_pos (jointTall z)) (n:=4)
  have hu := joint_carry_marked hp' hq' hi.1 hj.1 hc hv ht h₆ hm
  have hw := joint_carry hx hc hv ht h₆ hr
  rw [joint_value_pow] at hu hw
  change t^jointSaved z k b t n∣_ at hw
  obtain ⟨hr',hs',hl'⟩ := joint_gross hp' hq' hz' hi.1 hj.1 (Nat.dvd_refl _) hw
  have ho : 0<jointSaved z k b t n := by unfold jointSaved;omega
  have h₇ : n≤2*jointSaved z k b t n := by unfold jointSaved;omega
  exact ⟨i,j,ht,hn,h₁,h₂,lt_of_lt_of_le (joint_exp_lt ht _) (Nat.pow_le_pow_right
      (Nat.zero_lt_of_lt ht.large) (by unfold jointSaved;omega)),h₃,h₄,h₇,by omega,
    hi,hj,hl,hr',hs',hl',hu,h.joint_quarter (h.high_slot (by omega) hs hf hh).2.1
      hi.1 hj.1 hi.2.2.1 ht (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega))
        (Nat.dvd_trans hr' (residual_dvd ..)))⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_exact
