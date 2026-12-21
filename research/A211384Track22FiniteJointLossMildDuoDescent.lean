import A211384Track22FiniteJointLossMildDuoThree

/-!
# A descent test involving just three factorizations of nearby offsets
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointDuoBarrier (q z : Nat) :=
  let m:=q*(z/5)
  ∃ d,5*(m/5)<d ∧ d<m ∧ m≤d+3 ∧
    4≤d.primeFactors.card ∧
    (3∣d → 5≤d.primeFactors.card) ∧
    (¬2∣d → ¬3∣d → 6≤(jointMarginSet d).card) ∧
    3≤(jointMarginSet d).card ∧
    (∀ p∈jointMarginSet d,23≤p) ∧
    (∃ p∈jointMarginSet d,37≤p) ∧
    (q=41 → ∃ p∈jointMarginSet d,67≤p)

theorem Peak.joint_duo_barrier (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) (h₅ : 5∣z) (hq : 41≤q) (hq' : q≤43) :
    JointDuoBarrier q z := by
  obtain ⟨d,hl,ht,hu,_,ha,he⟩ := h.joint_jump_coarse hz hs hf hh hd ho hc h₅ hq
  have hm := h.joint_fold_support hz hs hf hh ho hc h₅
  refine ⟨d,hl,ht,hu,
    h.joint_sign_latest hz hs hf hh hd ho hc h₅ hq he ht hl hu ha hq',
    h.joint_duo_five hz hs hf hh hd ho hc h₅ hq he ht hl hu ha hq',
    h.joint_margin_empty hz hs hf hh hd ho hc h₅ hq he ht hl hu ha,
    h.joint_duo_three hz hs hf hh hd ho hc h₅ hq he ht hl hu ha hq',
    ?_,joint_sign_small hm ht hu hl,?_⟩
  · intro p hp
    obtain ⟨hb,hb',hc'⟩ := joint_margin_mem hp
    exact joint_margin_gap hm rfl hl ht hu hb hc' hb'
  · rintro rfl
    exact joint_sign_bound hm ht hu hl

theorem Peak.joint_duo_descent (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : 6*Q q (z-1)≤Q q z*a (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (h₅ : 5∣z) (hq : 41≤q) (hq' : q≤43) (he : ¬JointDuoBarrier q z) (hn : ¬Nat.Prime z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hn fun hf=>he (h.joint_duo_barrier hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hd)) ho hc h₅ hq hq')

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_duo_barrier
#print axioms A211384Rounding.Peak.joint_duo_descent
