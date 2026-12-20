import A211384Track22FiniteLaneTriple

/-!
# The rounding test at a widest binary peak with at most three prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem three_without_four (hz : 0<z) (ht : ThreeDistinct z) (hf : ¬SmallFour z) :
    ∃ r s t x, IsPrime r ∧ IsPrime s ∧ IsPrime t ∧ r<s ∧ s<t ∧ 0<x ∧
      ThreePrimesOnly r s t x ∧ z=r*(s*(t*x)) := by
  obtain ⟨p,q,r,hp,hq,hr,h₁,h₂⟩ := ht.fo_factors
  obtain ⟨x,hx⟩ := hp.triple hq hr h₁ h₂
  rw [Nat.mul_assoc,Nat.mul_assoc] at hx
  have hx' : 0<x := by
    by_cases ho : x=0
    · rw [ho,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero] at hx
      omega
    omega
  refine ⟨p,q,r,x,hp.prime,hq.prime,hr.prime,h₁,h₂,hx',?_,hx⟩
  intro s hs' hs
  rw [←hx] at hs
  have h₃ : Factor z s := ⟨hs',hs⟩
  by_contra hh
  apply hf
  by_cases h₇ : s<p
  · exact ⟨s,p,q,r,h₃,hp,hq,hr,h₇,h₁,h₂⟩
  by_cases h₈ : s<q
  · exact ⟨p,s,q,r,hp,h₃,hq,hr,by omega,h₈,h₂⟩
  by_cases h₉ : s<r
  · exact ⟨p,q,s,r,hp,hq,h₃,hr,h₁,by omega,h₉⟩
  exact ⟨p,q,r,s,hp,hq,hr,h₃,h₁,h₂,by omega⟩

theorem lane_binary_uniform :
    ∃ w, ∀ q z, Peak 2 q z → Widest 2 q z → w≤z →
      (test 2 q z).oneSided (a (z-1)+2) → (test 2 q z).fits (a (z-1)+2) →
      JumpAlternative 2 q z ∨ SmallFour z ∨ LaneTrace (2*q*z) z 1 := by
  obtain ⟨w,hw⟩ := lane_trace_uniform 1
  refine ⟨w+315,?_⟩
  intro q z h hv hz hs hf
  by_cases he : JumpAlternative 2 q z
  · exact .inl he
  have ht : ThreeDistinct z := Classical.byContradiction fun hc=>
    he (h.binary_two_price hv (by omega) hs hf hc).1
  right
  by_cases ho : SmallFour z
  · exact .inl ho
  obtain ⟨r,s,t,x,hr,h₁,h₂,hi,hj,hx,hc,rfl⟩ := three_without_four (by omega) ht ho
  obtain ⟨d,u,v,hl,hk,hd,he',hn,hu⟩ := h.lane_three_trace hr h₁ h₂ hi hj hx hc
    (by omega) hs hf he
  exact .inr (hw _ _ _ _ _ h.before (by omega) hl hk hd he' hn hu)

theorem lane_binary_descent :
    ∃ w, ∀ q z, Peak 2 q z → Widest 2 q z → w≤z → ¬Nat.Prime z →
      (test 2 q z).oneSided (a (z-1)+2) → ¬JumpAlternative 2 q z →
      ¬SmallFour z → ¬LaneTrace (2*q*z) z 1 →
      FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  obtain ⟨w,hw⟩ := lane_binary_uniform
  exact ⟨w+26,fun q z h hv hz hc hs he ho ht=>h.test_descent (by omega) hc fun hf=>
    ht (((hw q z h hv (by omega) hs hf).resolve_left he).resolve_left ho)⟩

end A211384Rounding
#print axioms A211384Rounding.three_without_four
#print axioms A211384Rounding.lane_binary_uniform
#print axioms A211384Rounding.lane_binary_descent
