import A211384Track22RidgeCheck

/-!
# Two large jumps forced by the one-sided estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Crossing.left_positive (h : Crossing p q z) : 0<(test p q z).left := by
  have hp := h.hp
  have hq := h.hq
  exact Nat.mul_pos h.gpos (Nat.lt_of_lt_of_le
    (positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))) (Nat.le_add_left _ _))

theorem Crossing.ridge_reset (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z) ∧
      2*a (p*z-1)<a (p*z) ∧ 2*a (q*z-1)<a (q*z) := by
  have hz := h.hz
  obtain ⟨_,hu,hv⟩ := Test.oneSided_both hs (pitch_pos h.hp (by omega))
    (pitch_pos h.hq (by omega)) h.left_positive hb hf h.valid
  have aux {r} (hr : 1<r) (hl : 2*a (r*z-1)<K r z*a z) :
      a (r*z)=modulus (r*z) ∧ 2*a (r*z-1)<a (r*z) := by
    have he : a (r*z)=modulus (r*z) :=
      Classical.byContradiction fun hn=>by have := before_pitch hr hz hn;omega
    exact ⟨he,by rwa [he,←pitch hr (by omega)]⟩
  obtain ⟨he,hh⟩ := aux h.hp hu
  obtain ⟨he',hh'⟩ := aux h.hq hv
  exact ⟨he,he',hh,hh'⟩

theorem Crossing.ridge_iff (h : Crossing p q z) (hb : 0<b)
    (hs : (test p q z).oneSided b) :
    (test p q z).fits b ↔ a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z) := by
  refine ⟨fun hf=>?_,fun he=>h.reset he.1 he.2 hb⟩
  obtain ⟨hp,hq,_⟩ := h.ridge_reset hb hs hf
  exact ⟨hp,hq⟩

theorem Crossing.ridge_base (h : Crossing p q z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hn : ¬(a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z))) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  have hz := h.hz
  have hf := fun ht => hn ((h.ridge_iff (by omega) hs).mp ht)
  refine ⟨?_,(h.witness (by omega : 1<z) (Nat.le_refl _) (Nat.one_dvd _) ?_).2.1⟩
  · intro d hh he
    have := Nat.mod_lt (a (z-1)+1) hh
    exact hf (Test.down he (by omega) (by unfold proposal next;omega))
  rwa [show proposal a z 1 z=a (z-1)+2 by unfold proposal next;omega]

end A211384Rounding
#print axioms A211384Rounding.Crossing.ridge_reset
#print axioms A211384Rounding.Crossing.ridge_iff
#print axioms A211384Rounding.Crossing.ridge_base
