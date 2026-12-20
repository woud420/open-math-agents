import A211384Track22OriginRange

/-!
# Counting available multiples for all prime pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_range (h : Peak p q z) (hp : 3≤p) (hq : 3≤q) (hz : 26≤z)
    (hw : w≤a (z-1)) : a (p*q)*w≤Q p z*a (q*z-1) := by
  have hn := lt_index h.pair.left.large (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at hn
  have ha := h.before.odd_origin_full h.pair.right hq hz hn
  have hb := Nat.le_trans (Nat.mul_le_mul_left (a q) hw)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<2)) ha)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (h.ridge_origin (.inl (by omega))))
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ hb)

theorem Peak.origin_count (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hw : 0<w) (hc : 2*w≤a (z-1)) :
    ExtraAvailable z (slots p q z) (multiplier (p*q*z)) w := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  by_cases hl : p=2
  · subst p
    exact h.interp_extra_binary hz hs hf hw hc
  by_cases hr : q=2
  · subst q
    obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
    have hh := h.symm.interp_extra_binary hz (oneSided_swap hs)
      ((h.symm.crossing (by omega)).reset h₂ h₁ (by omega)) hw hc
    rwa [slots_swap,Nat.mul_comm 2 p] at hh
  rcases hs with hs|hs
  · exact h.interp_extra_left hz hs hf hw hc (h.origin_range (by omega) (by omega) hz (by omega))
  have hh := h.symm.interp_extra_left hz (by
    simp only [Test.second,Test.first,test,T,G,C,L] at hs ⊢
    rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
      Nat.mul_comm (Q q (z-1))]
    exact hs) (by
    simp only [Test.fits,test,T,G,C,L] at hf ⊢
    rw [Nat.mul_comm q p,Nat.gcd_comm (Q q z),Nat.lcm_comm (a (q*z)),
      Nat.mul_comm (Q q (z-1)),Nat.mul_comm (side ..)]
    exact hf) hw hc (h.symm.origin_range (by omega) (by omega) hz (by omega))
  rwa [slots_swap,Nat.mul_comm q p] at hh

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_range
#print axioms A211384Rounding.Peak.origin_count
