import A211384Track22FiniteJointLossDepth

/-!
# A descending chain stops once complementary multiplicities exhaust their budget
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_length_step (hi : CornerIndex z i) (hu : CornerIndex z u) (hd : u∣i) :
    jointLength (z/i)≤jointLength (z/u) ∧
      (u< i → jointLength (z/i)<jointLength (z/u)) := by
  have hz := Nat.zero_lt_of_lt hi.2.1
  have h₁ := Nat.div_pos (Nat.le_of_dvd hz hi.2.2) hi.1
  have h₂ := Nat.div_pos (Nat.le_of_dvd hi.1 hd) hu.1
  have hh : z/u=(z/i)*(i/u) := by
    apply Nat.mul_right_cancel hu.1
    rw [Nat.div_mul_cancel hu.2.2,Nat.mul_assoc,Nat.div_mul_cancel hd,Nat.div_mul_cancel hi.2.2]
  rw [hh,joint_length_mul h₁ h₂]
  refine ⟨Nat.le_add_right ..,fun ht=>Nat.lt_add_of_pos_right (joint_length_pos ?_)⟩
  by_contra! he
  have hg := Nat.mul_le_mul_right u he
  rw [Nat.div_mul_cancel hd,Nat.one_mul] at hg
  omega

def jointDepth (z i j : Nat) := jointLength (z/i)+jointLength (z/j)

theorem CornerPrior.joint_step (h : CornerPrior z i j u v) (hi : CornerIndex z i)
    (hj : CornerIndex z j) : jointDepth z i j<jointDepth z u v := by
  obtain ⟨hu,hv,ha,hb,hc⟩ := h
  obtain ⟨h₁,h₂⟩ := joint_length_step hi hu ha
  obtain ⟨h₃,h₄⟩ := joint_length_step hj hv hb
  unfold jointDepth
  omega

theorem joint_route (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hc : ∀ i j, CornerIndex z i → CornerIndex z j → originJoint p q z d i j∣b)
    (hm : ∀ i j, CornerIndex z i → CornerIndex z j → ¬cornerRaw p q z i j∣d → jointDepth z i j≤m)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (ht : m<jointDepth z i j+n) :
    cornerRaw p q z i j∣b^n*d := by
  induction n generalizing i j with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact of_not_not fun hh=>Nat.not_lt_of_ge (hm _ _ hi hj hh) (by omega)
  | succ n ih =>
    have hl : cornerBefore p q z i j∣b^n*d := by
      apply (corner_before_spec hz).mpr
      intro u v hv
      have hg := hv.joint_step hi hj
      exact ih hv.1 hv.2.1 (by omega)
    have hp' := Nat.zero_lt_of_lt hp.large
    have hq' := Nat.zero_lt_of_lt hq.large
    have hr := Nat.pos_of_dvd_of_pos (corner_raw_need hp' hq' hz hi hj)
      (requirement_pos hp' hq' hz)
    have hh := hc _ _ hi hj
    unfold originJoint at hh
    rw [corner_identity hp hq hz hi hj] at hr hh ⊢
    rw [Nat.pow_succ']
    exact corner_strip_discount (Nat.pos_of_mul_pos_right hr) (Nat.pos_of_mul_pos_left hr) hl hh

theorem joint_route_cap (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z))
    (hc : ∀ i j, CornerIndex z i → CornerIndex z j → originJoint p q z d i j∣b)
    (hm : ∀ i j, CornerIndex z i → CornerIndex z j → ¬cornerRaw p q z i j∣d → jointDepth z i j≤m) :
    requirement p q z∣b^(m+1)*d := by
  rw [corner_exact hp hq hz ha hb]
  apply Finset.lcm_dvd
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (corner_pairs_iff hz).mp hij
  exact joint_route hp hq hz hc hm hi hj (by omega)

end A211384Rounding
#print axioms A211384Rounding.joint_length_step
#print axioms A211384Rounding.CornerPrior.joint_step
#print axioms A211384Rounding.joint_route
#print axioms A211384Rounding.joint_route_cap
