import A211384Track22FiniteJointLossFree

/-!
# Earlier composite descent and four simultaneous denominator comparisons with unrestricted q
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointDichotomy (p q z k b w : Nat) :=
  ∀ i j t x y, CornerIndex z i → CornerIndex z j → IsPrime t → 0<x → 0<y →
    jointLength (z/i)≤jointLimit z k →
    t^x∣multiplier (p*i) → t^y∣multiplier (q*j) → t^x≤b ∨ t^y≤w

theorem joint_free_descent (k d r : Nat) (hk : 0<k) (hd : 0<d) (hr : 3≤r) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 2*p+1≤2^k →
      ¬Nat.Prime z → (test p q z).oneSided (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → JointDichotomy p q z k (d*z.log2) r →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := joint_free_uniform k d r hk hd hr
  refine ⟨w+27,?_⟩
  intro p q z h hz hp hc hs hh he
  apply h.test_descent (by omega) hc
  intro hf
  have ht : 1^4≤a (z-1) := by rw [Nat.one_pow];exact positive (by omega)
  obtain ⟨i,j,t,x,y,ht,hx,hy,h₁,h₂,_,_,hu,hv,hm,_⟩ :=
    hw _ _ _ 1 h (by omega) hp hs hf hh (by decide) ht
  have := he i j t x y hu.1 hv.1 ht hx hy hm hu.2.2.2.2.1 hv.2.2.2.2.1
  omega

theorem joint_free_edges (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hb : CornerLower p q z b)
    (ht : t∣residual (cornerRaw p q z i j) (b*b*multiplier (p*q*z))) (hh : 1<t) :
    Nat.lcm i j=z ∧ CornerEdges p q z i j t := by
  have hu := Nat.pos_of_dvd_of_pos (corner_raw_need hp hq hz hi hj) (requirement_pos hp hq hz)
  rw [residual_cancel hu] at ht
  have h₁ := Nat.dvd_trans ht (residual_dvd ..)
  have he : Nat.lcm i j=z := by
    by_contra hn
    have ha := Nat.dvd_trans (corner_common hp hq hz hb.1 hi hj hn) (Nat.dvd_mul_left b b)
    have hc : t∣1 := Nat.dvd_trans h₁ ((residual_spec hu).mpr (by rw [Nat.one_mul];exact ha))
    exact Nat.ne_of_gt hh (Nat.eq_one_of_dvd_one hc)
  exact ⟨he,corner_edges hp hq hz (corner_rectangle hp hq hz hi hj hb he (Nat.dvd_refl _)) ht⟩

theorem Peak.joint_free_four (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hg : JointScale p p z k b) (hw : 3≤w) (hu : CornerLower p q z u) (hu' : 0<u)
    (ht : (u*u*multiplier (p*q*z))^4≤a (z-1)) (hv : 30000*w*jointBits z≤jointLog z) :
    ∃ i j t x y, IsPrime t ∧ 0<x ∧ 0<y ∧ b<t^x ∧ w<t^y ∧
      CornerSupply p z b (t^x) i ∧ CornerSupply q z w (t^y) j ∧
      jointLength (z/i)≤jointLimit z k ∧ Nat.lcm i j=z ∧ Nat.Coprime (z/i) (z/j) ∧
      t^(x+y-1)∣lossDiv p q z ∧ CornerEdges p q z i j (t^(x+y-1)) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz' : 0<z := by omega
  have hm := mul_pos_of_step (Nat.mul_pos (Nat.mul_pos hp hq) hz')
  have hc := Nat.mul_pos (Nat.mul_pos hu' hu') hm
  obtain ⟨i,j,t,x,y,ht',hx,hy,hb,hw',hd,hl,h₁,h₂,h₃,_⟩ := h.joint_free hz hs hf hh hg hw hc ht hv
  have h₄ : 1<t^(x+y-1) := Nat.one_lt_pow (by omega) ht'.large
  obtain ⟨hij,he⟩ := joint_free_edges hp hq hz' h₁.1 h₂.1 hu hd h₄
  rw [Nat.mul_comm (u*u),residual_cancel (requirement_pos hp hq hz'),
    ←need_greedy hp hq hz'] at hl
  exact ⟨i,j,t,x,y,ht',hx,hy,hb,hw',h₁,h₂,h₃,hij,(h₁.1.sep h₂.1 hij).2.2,
    Nat.dvd_trans hl (residual_dvd ..),he⟩

end A211384Rounding
#print axioms A211384Rounding.joint_free_descent
#print axioms A211384Rounding.joint_free_edges
#print axioms A211384Rounding.Peak.joint_free_four
