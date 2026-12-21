import A211384Track22FiniteJointLossMild

/-!
# Six prime factors with every deletion above the square of the second prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxRecDepth 5000 in
theorem Peak.joint_mild_large (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hc : z.primeFactors.card=6)
    (hq : 3≤q) (hl : ∀ i∈z.primeFactors,q^2< i) : False := by
  have he := h.high_slot (by omega) hs hf hh
  have ha := h.joint_mild_rise hz hs hf hh hd hq
  obtain ⟨hm,_,ht⟩ := h.step_resets (by omega) (by omega) hs hf
  have hb := h.modulus_square_high hz hs hf hh
  rw [←hm] at hb
  have hk : Q q z^2*(a z*a (Nat.sqrt z))≤a (z-1)^6 := by
    apply le_trans (Nat.mul_le_mul
      (Nat.pow_le_pow_left (joint_mild_quot h.pair.right (by omega) ht) _)
      (joint_mild_lower hc hm))
    rw [←Finset.prod_pow,←Finset.prod_mul_distrib,←hc,←Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _=>Nat.zero_le _)
    intro i hi
    have hi' := h.before.rung_repeat h.pair.right (by omega : 0<z)
      (Nat.le_mul_of_pos_left _ (by omega)) he.2.1 hi (by decide : 0<1)
      (k:=2) (by rw [Nat.mul_one];exact hl _ hi) hq
    rwa [Nat.one_mul] at hi'
  have hh₁ := he.1
  have hh₂ := Nat.le_sqrt.mpr (by omega : 35*35≤z)
  have hh₃ := le_trans (by decide : 14^2≤a 35) (term_mono hh₂)
  have hy := positive (by omega : 0<z-1)
  have hb' := Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (n:=2) (Nat.pow_pos (n:=2) hy))
  have hb₀ := Nat.pow_le_pow_left ha.le 2
  rw [Nat.mul_pow] at hb₀
  exact Nat.not_lt_of_ge hk (by
    rw [show a (z-1)^6=(a (z-1)^2)^2*a (z-1)^2 by ring]
    exact lt_of_lt_of_le hb' (le_trans (Nat.mul_le_mul_right _ hb₀) (le_trans
      (le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh₃)))))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild_large
