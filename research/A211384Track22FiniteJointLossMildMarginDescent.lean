import A211384Track22FiniteJointLossMildMarginResidue

/-!
# Descent unless an offset of the first deletion has many large primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointMarginBarrier (q z : Nat) :=
  let m:=q*(z/5)
  ∃ d,5*(m/5)<d ∧ d<m ∧ m≤d+3 ∧
    27*a (d-1)<a d ∧ a d=modulus d ∧ a m≤1458*a d ∧
    (∀ p∈jointMarginSet d,23≤p) ∧
    (¬6∣d → 3≤(jointMarginSet d).card) ∧
    (q≤43 → 2≤(jointMarginSet d).card) ∧
    (q=47 → ∃ p∈jointMarginSet d,p^23%47≠1)

theorem Peak.joint_margin_barrier (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q) :
    JointMarginBarrier q z := by
  obtain ⟨d,hl,ht,hu,hj,ha,he⟩ := h.joint_jump_coarse hz hs hf hh hd ho hc h₅ hq
  have hn := h.joint_margin_skip hz hs hf hh hd ho hc h₅ hq he ht hl hu ha
  refine ⟨d,hl,ht,hu,hj,ha,he,?_,hn,?_,?_⟩
  · intro p hp
    obtain ⟨ha,hb,hc'⟩ := joint_margin_mem hp
    exact joint_margin_gap (h.joint_fold_support hz hs hf hh ho hc h₅)
      rfl hl ht hu ha hc' hb
  · intro hq'
    by_cases hg : 6∣d
    · exact h.joint_margin_six hz hs hf hh hd ho hc h₅ hq he ht hl hu ha hg hq'
    exact le_trans (by decide : 2≤3) (hn hg)
  · rintro rfl
    exact joint_margin_residue ht hu (Nat.zero_lt_of_lt hl)

theorem Peak.joint_margin_descent (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : 6*Q q (z-1)≤Q q z*a (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (h₅ : 5∣z) (hq : 41≤q) (he : ¬JointMarginBarrier q z) (hn : ¬Nat.Prime z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hn fun hf=>he (h.joint_margin_barrier hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hd)) ho hc h₅ hq)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_margin_barrier
#print axioms A211384Rounding.Peak.joint_margin_descent
