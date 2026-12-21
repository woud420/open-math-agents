import A211384Track22FiniteJointLossMildSignCount

/-!
# Descending when the near offset fails a prime count or a Jacobi constraint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointSignBarrier (q z : Nat) :=
  let m:=q*(z/5)
  ∃ d,5*(m/5)<d ∧ d<m ∧ m≤d+3 ∧
    27*a (d-1)<a d ∧ a d=modulus d ∧ a m≤1458*a d ∧
    3≤d.primeFactors.card ∧
    (q≤43 → 4≤d.primeFactors.card) ∧
    (¬2∣d → q≤43 → 4≤(jointMarginSet d).card) ∧
    (¬2∣d → ¬3∣d → 6≤(jointMarginSet d).card) ∧
    (∃ p∈jointMarginSet d,37≤p) ∧
    (q=41 → ∃ p∈jointMarginSet d,67≤p) ∧
    (q=47 → (jointMarginSet d).card≤1 → ∃ p∈jointMarginSet d,229≤p) ∧
    JointSign d (11*13) ∧ JointSign d (7*17) ∧ JointSign d (7*11*19) ∧
    JointSign d (13*17*19)

theorem Peak.joint_sign_barrier (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q) :
    JointSignBarrier q z := by
  obtain ⟨d,hl,ht,hu,hj,ha,he⟩ := h.joint_jump_coarse hz hs hf hh hd ho hc h₅ hq
  have hm := h.joint_fold_support hz hs hf hh ho hc h₅
  refine ⟨d,hl,ht,hu,hj,ha,he,
    h.joint_sign_final hz hs hf hh hd ho hc h₅ hq he ht hl hu ha,
    h.joint_sign_latest hz hs hf hh hd ho hc h₅ hq he ht hl hu ha,
    h.joint_margin_odd hz hs hf hh hd ho hc h₅ hq he ht hl hu ha,
    h.joint_margin_empty hz hs hf hh hd ho hc h₅ hq he ht hl hu ha,
    joint_sign_small hm ht hu hl,?_,?_,joint_sign_common hm ht hu (Nat.zero_lt_of_lt hl)⟩
  · rintro rfl
    exact joint_sign_bound hm ht hu hl
  · rintro rfl
    exact joint_sign_unique hm ht hu hl

theorem Peak.joint_sign_descent (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : 6*Q q (z-1)≤Q q z*a (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (h₅ : 5∣z) (hq : 41≤q) (he : ¬JointSignBarrier q z) (hn : ¬Nat.Prime z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hn fun hf=>he (h.joint_sign_barrier hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hd)) ho hc h₅ hq)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_sign_barrier
#print axioms A211384Rounding.Peak.joint_sign_descent
