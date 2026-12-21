import A211384Track22FiniteJointLossMildSignReject

/-!
# Distinct lower limits for solitary and repeated large prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_sign_unique (he : z.primeFactors={5,7,11,13,17,19})
    (ht : d<47*(z/5)) (hu : 47*(z/5)≤d+3) (hl : 5*((47*(z/5))/5)<d)
    (hc : (jointMarginSet d).card≤1) :
    ∃ p∈jointMarginSet d,229≤p := by
  have hd := Nat.zero_lt_of_lt hl
  obtain ⟨p,hp,h₄⟩ := joint_sign_seven he ht hu hd
  obtain ⟨ha,hb,hs⟩ := joint_margin_mem hp
  have hv := joint_margin_gap he rfl hl ht hu ha hs hb
  obtain ⟨h₁,h₂,h₃,_⟩ := joint_sign_common he ht hu hd
  have hk {b : Nat} (h : JointSign d b) : jacobiSym p b = -1 := by
    obtain ⟨r,hr,hg⟩ := h
    rw [Finset.card_le_one.mp hc p hp r hr]
    exact hg
  exact ⟨p,hp,joint_sign_reject ha hv (hk h₁) (hk h₂) (hk h₃) h₄⟩

theorem joint_sign_small (he : z.primeFactors={5,7,11,13,17,19})
    (ht : d<q*(z/5)) (hu : q*(z/5)≤d+3) (hl : 5*((q*(z/5))/5)<d) :
    ∃ p∈jointMarginSet d,37≤p := by
  obtain ⟨_,_,⟨p,hp,hh⟩,_⟩ := joint_sign_common he ht hu (Nat.zero_lt_of_lt hl)
  obtain ⟨ha,hb,hs⟩ := joint_margin_mem hp
  have hv := joint_margin_gap he rfl hl ht hu ha hs hb
  refine ⟨p,hp,?_⟩
  have hp' := prime_iff.mp ha
  by_contra! hf
  clear * - hv hf hh hp'
  interval_cases p <;> first | exact False.elim ((by decide : ¬ Nat.Prime _) hp') | norm_num at hh

end A211384Rounding
#print axioms A211384Rounding.joint_sign_unique
#print axioms A211384Rounding.joint_sign_small
