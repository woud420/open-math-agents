import A211384Track22FiniteJointLossOrbitFull29

/-!
# Three prices when the third prime is at least seventeen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_full_five_high (h : Prior n) (o : JointFull z 5 r s t u v w)
    (hc : ¬Nat.Prime z) (hn : z≤n) (hi : 17≤s) :
    (∏ i∈z.primeFactors,jointHept z i)≤a (z-1)^7 := by
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  obtain ⟨hr,_,_,_,_,_,hl,hm,hk,_⟩ := o.five
  have h₇ := hm hi
  have c₁ := h.joint_hept_single hc hn o.fs (by omega)
  have c₂ := h.joint_hept_single hc hn o.ft (by omega)
  have c₃ := h.joint_hept_single hc hn o.fu (by omega)
  have c₄ := h.joint_hept_single hc hn o.fv (by omega)
  rw [o.hset]
  repeat rw [Finset.prod_insert (by simp;omega)]
  rw [Finset.prod_singleton]
  by_cases he : r=7
  · subst r
    by_cases he' : 31≤v
    · have c₅ := h.joint_full_fours hc hn o.fp o.fr o.fv o.fw he' h₇.2.2
      exact le_trans (le_of_eq (by ac_rfl)) (le_trans
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c₅ c₁) c₂) c₃) (le_of_eq (by ring)))
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hk hi (by omega)
    have c₅ := h.joint_full_pair29 hc hn o.fp o.fr o.fs o.fv o.fw h₇.2.2
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans
      (Nat.mul_le_mul (Nat.mul_le_mul c₅ c₂) c₃) (le_of_eq (by ring)))
  by_cases h₈ : r=13
  · have c₅ := h.joint_full_stack hc hn o.fp o.ft o.fw (.inr (by omega)) h₇.2.2
    have c₆ := h.joint_hept_two_more hc hn o.fr o.fs (by omega) hi
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c₅ c₆) c₃) c₄) (le_of_eq (by ring)))
  have c₅ := h.joint_full_stack hc hn o.fp o.fr o.fw (by omega) h₇.2.2
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c₅ c₁) c₂) c₃) c₄) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_full_five_high
