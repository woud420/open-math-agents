import A211384Track22InterpExtraAvailable

/-!
# A count for both orientations of a binary peak
-/
namespace A211384Rounding

variable {q z w : Nat}

theorem Peak.interp_extra_binary (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hw : 0<w) (hc : 2*w≤a (z-1)) :
    ExtraAvailable z (slots 2 q z) (multiplier (2*q*z)) w := by
  have hq := h.pair.right.large
  have ho := h.pair.odd
  have hn := lt_index (by decide : 1<2) (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at hn
  have ha := h.before.halving_binary h.pair.right (by omega) hz hn
  have hb := (h.halving_binary hz (by omega) hs hf).1
  rcases hs with hs|hs
  · refine h.interp_extra_left hz hs hf hw hc ?_
    have hv := Nat.mul_le_mul (Nat.le_trans ha (Nat.le_of_lt hb)) (by omega : w≤a (z-1))
    rw [quot] at hv
    exact Nat.le_trans hv (Nat.le_trans (term_mono (prev_index hq (by omega)))
      (Nat.le_mul_of_pos_left _ (q_pos (by decide) (by omega))))
  have hh := h.symm.interp_extra_left hz (by
    simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
    rw [Nat.mul_comm q 2,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
      Nat.mul_comm (Q q (z-1))]
    exact hs) (by
    simp only [Test.fits,test,T,G,C,L] at hf ⊢
    rw [Nat.mul_comm q 2,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
      Nat.mul_comm (Q q (z-1)),Nat.mul_comm (side ..)]
    exact hf) hw hc (by
      rw [Nat.mul_comm q 2]
      exact Nat.mul_le_mul ha (Nat.le_trans (by omega : w≤a (z-1)) (term_mono (by omega))))
  rwa [slots_swap,Nat.mul_comm q 2] at hh

end A211384Rounding
#print axioms A211384Rounding.Peak.interp_extra_binary
