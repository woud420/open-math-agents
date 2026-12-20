import A211384Track22FiniteJointLossUsual

/-!
# Descent when all earlier multiplier intersections have small prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointSmooth (p q z k b : Nat) :=
  ∀ i j t n, CornerIndex z i → CornerIndex z j → IsPrime t → 0<n →
    jointDepth z i j≤jointLimit z k →
    t^n∣multiplier (p*i) → t^n∣multiplier (q*j) → t^n≤b

theorem Peak.joint_smooth_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p q z+1))
    (hg : JointScale p q z k b) (he : JointSmooth p q z k b) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have ht : 1^4≤a (z-1) := by rw [Nat.one_pow];exact positive (by omega)
  obtain ⟨i,j,t,n,hi,hj,ht,hn,hw,_,_,hu,hv,hm⟩ :=
    h.joint_surge hz hs hf hh hg (by decide : 0<1) ht
  exact Nat.not_le_of_gt hw (he i j t n hi hj ht hn hm hu.2.2.2.2.1 hv.2.2.2.2.1)

theorem joint_smooth_uniform (k d : Nat) (hk : 0<k) (hd : 0<d) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 2*p+1≤2^k → 2*q+1≤2^k →
      ¬Nat.Prime z → (test p q z).oneSided (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → JointSmooth p q z k (d*z.log2) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := joint_scale_uniform k d hk hd
  refine ⟨w+27,?_⟩
  intro p q z h hz hp hq hc hs hh
  exact h.joint_smooth_descent (by omega) hc hs hh (hw _ _ _ (by omega) hp hq)

theorem Peak.joint_surge_four (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hg : JointScale p q z k b) (hu : CornerLower p q z u) (hu' : 0<u)
    (ht : (u*u*multiplier (p*q*z))^4≤a (z-1)) :
    CornerFour p q z b := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' : 0<z := by omega
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp hq) hz')
  have hv := Nat.mul_pos (Nat.mul_pos hu' hu') hm
  obtain ⟨i,j,t,n,hi,hj,ht',hn,hw,hd,hl,h₁,h₂,_⟩ := h.joint_surge hz hs hf hh hg hv ht
  have hb := hg.2.2.2.2.2.2
  obtain ⟨hy,he⟩ := corner_settled hp hq hz' hi hj hu hd (by omega)
  rw [Nat.mul_comm (u*u),residual_cancel (requirement_pos hp hq hz'),
    ←need_greedy hp hq hz'] at hl
  exact ⟨i,j,t,n,ht',hn,hw,h₁,h₂,Nat.dvd_trans hl (residual_dvd ..),hy,(hi.sep hj hy).2.2,he⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_smooth_descent
#print axioms A211384Rounding.joint_smooth_uniform
#print axioms A211384Rounding.Peak.joint_surge_four
