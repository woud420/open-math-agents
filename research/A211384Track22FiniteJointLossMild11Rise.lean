import A211384Track22FiniteJointLossMild11Pay

/-!
# The predecessor rise must stay below the first two projected rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.joint_mild11_keep (h : Peak 2 q (p*x)) (hz : 27≤p*x)
    (hs : (test 2 q (p*x)).oneSided (a (p*x-1)+2)) (hf : (test 2 q (p*x)).fits (a (p*x-1)+2))
    (hh : a (p*x-1)<2*(slots 2 q (p*x)+1))
    (o : JointOrbit (p*x) p r s t u v) (hp : p<q) (hr : q≤r) :
    42*a (q*(p*x))≤Q 2 (p*x)*a (p*x-1)*(a (p*x)*a (q*x)) := by
  by_contra! he
  obtain ⟨hm,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₁ := h.modulus_square_high hz hs hf hh
  rw [←hm] at h₁
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have hq := h.pair.right.large
  have h₂ := o.hs
  have h₃ := o.mild11_upper h.before hx (Nat.le_mul_of_pos_left _ (by omega))
    (joint_orbit_factor o.fp).prime h.pair.right hm ha hb (.inl rfl) (by omega)
    (by omega) (.inl ⟨hr,rfl⟩)
  rw [Nat.one_mul] at h₃
  have hv := slot_gcd h
  exact A211384Rounding.joint_mild11_keep (positive (by omega)) h₃ (by omega) he h₁.le

theorem Peak.joint_mild11_pay (h : Peak 2 q (p*x)) (hz : 27≤p*x)
    (hs : (test 2 q (p*x)).oneSided (a (p*x-1)+2)) (hf : (test 2 q (p*x)).fits (a (p*x-1)+2))
    (hh : a (p*x-1)<2*(slots 2 q (p*x)+1))
    (o : JointOrbit (p*x) p r s t u v) (hp : 2*p<q) (hr : r<q) (hk : q≤s) :
    42*a (q*(p*x))≤Q 2 (p*x)*a (p*x-1)*(a (q*(p*(x/r)))*a (q*x)) := by
  by_contra! he
  obtain ⟨hm,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₁ := h.modulus_square_high hz hs hf hh
  rw [←hm] at h₁
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<p*x)
  have hq := h.pair.right.large
  have h₃ := o.mild11_upper h.before hx (Nat.le_mul_of_pos_left _ (by omega))
    (joint_orbit_factor o.fp).prime h.pair.right hm ha hb (.inr rfl) (by omega)
    hk (.inr ⟨hr,rfl⟩)
  have hv := slot_gcd h
  have h₄ : a (p*x-1)≤2*Q 2 (p*x) := by omega
  apply A211384Rounding.joint_mild11_pay (positive (by omega)) h₃ h₄ he
  rw [←quot,Nat.pow_succ,Nat.mul_comm (a (p*x-1)^2),←Nat.mul_assoc]
  exact Nat.mul_le_mul h₄ h₁.le

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild11_keep
#print axioms A211384Rounding.Peak.joint_mild11_pay
