import A211384Track22FiniteJointLossMild5Twin

/-!
# Spacing of six primes on an odd branch
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointMild5Line (r u v : Nat) :=
  (r=7 ∧ 17≤u ∧ 19≤v) ∨ (r=11 ∧ 19≤u ∧ 23≤v) ∨
  (r=13 ∧ 23≤u ∧ 29≤v) ∨ (r=17 ∧ 29≤u ∧ 31≤v) ∨
  (r=19 ∧ 31≤u ∧ 37≤v) ∨ (23≤r ∧ 37≤u ∧ 37≤v ∧ r<u ∧ r<v)

theorem joint_mild5_step (h : IsPrime p) (hp : 7≤p) :
    (7≤r → r<p → 11≤p) ∧
    (11≤r → r<p → 13≤p) ∧
    (13≤r → r<p → 17≤p) ∧
    (17≤r → r<p → 19≤p) ∧
    (19≤r → r<p → 23≤p) ∧
    (23≤r → r<p → 29≤p) ∧
    (29≤r → r<p → 31≤p) ∧
    (31≤r → r<p → 37≤p) := by
  have := joint_orbit_primes h (by omega)
  repeat' first | constructor | omega

theorem JointOrbit.mild5_line (o : JointOrbit z p r s t u v) : JointMild5Line r u v := by
  have hi := o.hl
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := joint_orbit_primes (joint_orbit_factor o.fr).prime (by omega)
  have hr : r=7 ∨ r=11 ∨ r=13 ∨ r=17 ∨ r=19 ∨ 23≤r := by omega
  have h₇ := joint_mild5_step (r:=r) (joint_orbit_factor o.fs).prime (by omega)
  have h₈ := joint_mild5_step (r:=s) (joint_orbit_factor o.ft).prime (by omega)
  have h₉ := joint_mild5_step (r:=t) (joint_orbit_factor o.fu).prime (by omega)
  have h₁₀ := joint_mild5_step (r:=u) (joint_orbit_factor o.fv).prime (by omega)
  unfold JointMild5Line
  rcases hr with h|h|h|h|h|h
  · have hs := h₇.1 h.ge h₂
    have ht := h₈.2.1 hs h₃
    have hu := h₉.2.2.1 ht h₄
    have hv := h₁₀.2.2.2.1 hu h₅
    exact .inl ⟨h,hu,hv⟩
  · have hs := h₇.2.1 h.ge h₂
    have ht := h₈.2.2.1 hs h₃
    have hu := h₉.2.2.2.1 ht h₄
    have hv := h₁₀.2.2.2.2.1 hu h₅
    exact .inr (.inl ⟨h,hu,hv⟩)
  · have hs := h₇.2.2.1 h.ge h₂
    have ht := h₈.2.2.2.1 hs h₃
    have hu := h₉.2.2.2.2.1 ht h₄
    have hv := h₁₀.2.2.2.2.2.1 hu h₅
    exact .inr (.inr (.inl ⟨h,hu,hv⟩))
  · have hs := h₇.2.2.2.1 h.ge h₂
    have ht := h₈.2.2.2.2.1 hs h₃
    have hu := h₉.2.2.2.2.2.1 ht h₄
    have hv := h₁₀.2.2.2.2.2.2.1 hu h₅
    exact .inr (.inr (.inr (.inl ⟨h,hu,hv⟩)))
  · have hs := h₇.2.2.2.2.1 h.ge h₂
    have ht := h₈.2.2.2.2.2.1 hs h₃
    have hu := h₉.2.2.2.2.2.2.1 ht h₄
    have hv := h₁₀.2.2.2.2.2.2.2 hu h₅
    exact .inr (.inr (.inr (.inr (.inl ⟨h,hu,hv⟩))))
  · have hs := h₇.2.2.2.2.2.1 h h₂
    have ht := h₈.2.2.2.2.2.2.1 hs h₃
    have hu := h₉.2.2.2.2.2.2.2 ht h₄
    exact .inr (.inr (.inr (.inr (.inr (⟨h,hu,le_trans hu h₅.le,by omega,by omega⟩)))))

end A211384Rounding
#print axioms A211384Rounding.joint_mild5_step
#print axioms A211384Rounding.JointOrbit.mild5_line
