import A211384Track22FiniteCornerUniform

/-!
# A common power independent of all earlier denominator bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerAll (p q z b : Nat) :=
  ∀ i j, CornerIndex z i → CornerIndex z j → cornerNew p q z i j∣b

theorem corner_all_depth (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hc : CornerAll p q z b)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (ht : i+j≤d) :
    cornerRaw p q z i j∣b^(i.log2+j.log2+1) := by
  induction d generalizing i j with
  | zero => have := hi.1;omega
  | succ d ih =>
    have hl : cornerBefore p q z i j∣b^(i.log2+j.log2) := by
      apply (corner_before_spec hz).mpr
      intro v w hv
      have hg := hv.depth hi hj
      have h₁ := hv.2.2.2.2
      exact Nat.dvd_trans (ih hv.1 hv.2.1 (by omega)) (Nat.pow_dvd_pow _ hg)
    rw [corner_identity hp hq hz hi hj,Nat.pow_succ']
    exact Nat.mul_dvd_mul (hc _ _ hi hj) hl

theorem corner_all_cap (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hc : CornerAll p q z b) :
    requirement p q z∣b^(2*z.log2-1) := by
  rw [corner_exact hp hq hz ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  have h₁ := tie_log_drop hi.1 hi.2.1 hi.2.2
  have h₂ := tie_log_drop hj.1 hj.2.1 hj.2.2
  change cornerRaw p q z i j∣_
  exact Nat.dvd_trans (corner_all_depth hp hq hz hc hi hj (Nat.le_refl _))
    (Nat.pow_dvd_pow _ (by omega))

theorem Peak.corner_one (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : 2*2^(10*b*(2*z.log2-1))≤a (z-1)) : ¬CornerAll p q z (Nat.lcmUpto b) := by
  intro hc
  obtain ⟨_,h₁,h₂⟩ := h.step_resets (by omega) (by omega) hs hf
  have hg := Nat.le_of_dvd (Nat.pow_pos (Nat.lcmUpto_pos b))
    (corner_all_cap h.pair.left h.pair.right (by omega) h₁ h₂ hc)
  have hv := Nat.le_trans (corner_slot_limit h.pair.left.large h.pair.right.large (by omega)) hg
  have := Nat.le_trans hv (Nat.pow_le_pow_left (tie_lcm_limit b) _)
  rw [Nat.pow_mul] at ht
  omega

end A211384Rounding
#print axioms A211384Rounding.corner_all_depth
#print axioms A211384Rounding.corner_all_cap
#print axioms A211384Rounding.Peak.corner_one
