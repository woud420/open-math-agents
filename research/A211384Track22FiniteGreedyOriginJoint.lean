import A211384Track22FiniteGreedyOriginBlock
import A211384Track22FiniteCornerAll

/-!
# Charging only the part left after a common cancellation on every corner
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originJoint (p q z d i j : Nat) :=
  Nat.gcd (residual (cornerRaw p q z i j) d) (cornerNew p q z i j)

theorem origin_joint_depth (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hc : ∀ i j, CornerIndex z i → CornerIndex z j → originJoint p q z d i j∣b)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (ht : i+j≤n) :
    cornerRaw p q z i j∣b^(i.log2+j.log2+1)*d := by
  induction n generalizing i j with
  | zero => have := hi.1;omega
  | succ n ih =>
    have hl : cornerBefore p q z i j∣b^(i.log2+j.log2)*d := by
      apply (corner_before_spec hz).mpr
      intro v w hv
      have hg := hv.depth hi hj
      have h₁ := hv.2.2.2.2
      exact Nat.dvd_trans (ih hv.1 hv.2.1 (by omega)) (Nat.mul_dvd_mul_right
        (Nat.pow_dvd_pow _ hg) _)
    have hr : 0<cornerRaw p q z i j := Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos
      (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1))
      (positive (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hj.1)))

    have hh := hc _ _ hi hj
    unfold originJoint at hh
    rw [corner_identity hp hq hz hi hj] at hr hh ⊢
    rw [Nat.pow_succ']
    exact corner_strip_discount (Nat.pos_of_mul_pos_right hr) (Nat.pos_of_mul_pos_left hr) hl hh

theorem origin_joint_cap (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hc : ∀ i j, CornerIndex z i → CornerIndex z j → originJoint p q z d i j∣b) :
    requirement p q z∣b^(2*z.log2-1)*d := by
  rw [corner_exact hp hq hz ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  have h₁ := tie_log_drop hi.1 hi.2.1 hi.2.2
  have h₂ := tie_log_drop hj.1 hj.2.1 hj.2.2
  change cornerRaw p q z i j∣_
  exact Nat.dvd_trans (origin_joint_depth hp hq hz hc hi hj (Nat.le_refl _))
    (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow _ (by omega)) _)

end A211384Rounding
#print axioms A211384Rounding.origin_joint_depth
#print axioms A211384Rounding.origin_joint_cap
