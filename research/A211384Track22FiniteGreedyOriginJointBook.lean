import A211384Track22FiniteGreedyOriginJointSum

/-!
# A common factor per step and supplemental charges only at designated cells
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset (Nat × Nat)} {f : Nat × Nat → Nat}

theorem OriginPaid.depth (h : OriginPaid p q z d b l f)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (ht : i+j≤n) :
    cornerRaw p q z i j∣b^(i.log2+j.log2+1)*originPairSum l f (i+j)*d := by
  induction n generalizing i j with
  | zero => have := hi.1;omega
  | succ n ih =>
    have hl : cornerBefore p q z i j∣b^(i.log2+j.log2)*originPairSum l f (i+j-1)*d := by
      apply (corner_before_spec hz).mpr
      intro v w hv
      have hg := hv.depth hi hj
      have h₁ := hv.2.2.2.2
      exact Nat.dvd_trans (ih hv.1 hv.2.1 (by omega)) (Nat.mul_dvd_mul_right
        (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (origin_pair_sum_dvd (by omega) _ _)) _)
    have hr : 0<cornerRaw p q z i j := Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos
      (positive (Nat.mul_pos (Nat.zero_lt_of_lt hp.large) hi.1))
      (positive (Nat.mul_pos (Nat.zero_lt_of_lt hq.large) hj.1)))
    have hv := h.row hi hj
    let u := originJoint p q z d i j
    have hv' : Nat.gcd (residual (cornerRaw p q z i j) d) (cornerNew p q z i j)∣u :=
      Nat.dvd_refl _
    rw [corner_identity hp hq hz hi hj] at hr hv' ⊢
    apply Nat.dvd_trans (corner_strip_discount (Nat.pos_of_mul_pos_right hr)
      (Nat.pos_of_mul_pos_left hr) hl hv')
    rw [Nat.pow_succ,Nat.mul_left_comm u,Nat.mul_assoc (b^_) b]
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ hv) _

theorem OriginPaid.top (h : OriginPaid p q z d b l f) (hp : IsPrime p) (hq : IsPrime q)
    (hz : 0<z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    requirement p q z∣b^(2*z.log2-1)*(∏ w∈l,f w)*d := by
  rw [corner_exact hp hq hz ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  have h₁ := tie_log_drop hi.1 hi.2.1 hi.2.2
  have h₂ := tie_log_drop hj.1 hj.2.1 hj.2.2
  change cornerRaw p q z i j∣_
  exact Nat.dvd_trans (h.depth hp hq hz hi hj (Nat.le_refl _))
    (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega))
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))) _)

end A211384Rounding
#print axioms A211384Rounding.OriginPaid.depth
#print axioms A211384Rounding.OriginPaid.top
