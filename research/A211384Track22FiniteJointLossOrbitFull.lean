import A211384Track22FiniteJointLossOrbitBound
import A211384Track22FiniteSevenFactors

/-!
# A finite set of supports without restrictions on the high slot multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointOrbit.decomp (o : JointOrbit z p r s t u v) :
    ∃ x, 0<x ∧ z=p*(r*(s*(t*(u*(v*x))))) := by
  obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).six_dvd (joint_orbit_factor o.fr)
    (joint_orbit_factor o.fs) (joint_orbit_factor o.ft) (joint_orbit_factor o.fu)
    (joint_orbit_factor o.fv) o.hr o.hs o.ht o.hu o.hv
  refine ⟨x,Nat.pos_of_mul_pos_left (hx ▸ o.pos : 0<p*(r*(s*(t*(u*v))))*x),?_⟩
  simpa only [Nat.mul_assoc] using hx

theorem Peak.joint_orbit_full (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (o : JointOrbit z p r s t u v) :
    p<127 ∧ v<p*t ∧ v<4*p^2 := by
  have hc : ¬Nat.Prime z := by
    intro h'
    have hl := o.hl
    have hp := ((prime_iff.mpr h').factors p (joint_orbit_factor o.fp).dvd)
    have hr := ((prime_iff.mpr h').factors r (joint_orbit_factor o.fr).dvd)
    have := o.hr
    omega
  refine ⟨h.joint_orbit_least hz hs hf hh hc o,?_⟩
  by_contra! h₀
  have h₁ : p*t≤v ∨ 4*p^2≤v := by omega
  obtain ⟨x,hx,hd⟩ := o.decomp
  have := h.pair.right.large
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have h₂ := o.cost hx hd hm ha
  have h₃ := h.before.joint_orbit_bound (joint_orbit_factor o.fp).prime
    (joint_orbit_factor o.fr).prime (joint_orbit_factor o.fs).prime
    (joint_orbit_factor o.ft).prime (joint_orbit_factor o.fu).prime
    hx o.hl o.hr o.hs o.ht o.hu o.hv h₁ hd (Nat.le_mul_of_pos_left _ (by omega))
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left 8 h₂) h₃)
    (h.binary_odd_high (by omega) hs hf hh).2

def JointOrbitFinite (z : Nat) :=
  ∃ p r s t u v, JointOrbit z p r s t u v ∧ p<127 ∧ v<p*t ∧ v<4*p^2

end A211384Rounding
#print axioms A211384Rounding.JointOrbit.decomp
#print axioms A211384Rounding.Peak.joint_orbit_full
