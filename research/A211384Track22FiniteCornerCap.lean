import A211384Track22FiniteCornerDepth

/-!
# Bounding the entire denominator by one factor per full level
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def cornerLevel (z i j : Nat) := i.log2+j.log2+2-z.log2

theorem corner_depth_bound (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hb : CornerBound p q z u) (hc : CornerFull p q z b)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (ht : i+j≤d) :
    cornerRaw p q z i j∣b^(cornerLevel z i j)*u := by
  induction d generalizing i j with
  | zero => have := hi.1;omega
  | succ d ih =>
    by_cases he : Nat.lcm i j=z
    · have hh := corner_lcm_depth hi hj he
      have hd : 0<cornerLevel z i j := by unfold cornerLevel;omega
      have hl : cornerBefore p q z i j∣b^(cornerLevel z i j-1)*u := by
        apply (corner_before_spec hz).mpr
        intro v w hv
        have hg := hv.depth hi hj
        have h₁ := hv.2.2.2.2
        refine Nat.dvd_trans (ih hv.1 hv.2.1 (by omega)) (Nat.mul_dvd_mul_right ?_ _)
        apply Nat.pow_dvd_pow
        unfold cornerLevel
        omega
      have hv := Nat.mul_dvd_mul (hc _ _ hi hj he) hl
      rw [←Nat.mul_assoc,←Nat.pow_succ',show (cornerLevel z i j-1).succ=cornerLevel z i j
        by omega] at hv
      rwa [corner_identity hp hq hz hi hj]
    exact Nat.dvd_mul_left_of_dvd (corner_common (Nat.zero_lt_of_lt hp.large)
      (Nat.zero_lt_of_lt hq.large) hz hb hi hj he) _

theorem corner_cap (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hc : CornerBound p q z u) (hd : CornerFull p q z b) :
    requirement p q z∣b^z.log2*u := by
  rw [corner_exact hp hq hz ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  have h₁ := tie_log_drop hi.1 hi.2.1 hi.2.2
  have h₂ := tie_log_drop hj.1 hj.2.1 hj.2.2
  apply Nat.dvd_trans (corner_depth_bound hp hq hz hc hd hi hj (Nat.le_refl _))
  exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow _ (by unfold cornerLevel;omega)) _

end A211384Rounding
#print axioms A211384Rounding.corner_depth_bound
#print axioms A211384Rounding.corner_cap
