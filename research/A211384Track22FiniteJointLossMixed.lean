import A211384Track22FiniteJointLossLinks
import A211384Track22StepPair
import A211384Track22FiniteHalfLoss

/-!
# Surviving bases have at least two different prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointMixed (z : Nat) :=
  ∀ r, ∃ s, IsPrime s ∧ s∣z ∧ s≠r

theorem Peak.joint_mixed (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2)) : JointMixed z := by
  intro r
  by_cases he : ThreeDistinct z
  · obtain ⟨u,v,t,hu,hv,_,hl,_,_,hu',hv',_⟩ := he
    by_cases hr : u=r
    · exact ⟨v,hv,hv',by omega⟩
    exact ⟨u,hu,hu',hr⟩
  obtain ⟨u,v,x,hu,hv,hl,_,h₀,_⟩ := h.step_nopair (by omega) (by omega) hs hf he
  rw [h₀]
  by_cases hr : u=r
  · exact ⟨v,hv,Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _,by omega⟩
  exact ⟨u,hu,Nat.dvd_mul_right ..,hr⟩

theorem JointMixed.proper (h : JointMixed (r*x)) (hr : IsPrime r)
    (hx : 0<x) : 1<x := by
  obtain ⟨s,hs,hd,he⟩ := h r
  by_contra! hl
  rw [show x=1 by omega,Nat.mul_one] at hd
  exact he ((hr.factors s hd).resolve_left (by have := hs.large;omega))

theorem JointMixed.level (h : JointMixed x) (hr : r∈x.primeFactors)
    (hj : j<spanLadder x r) : 1<x/spanLevel r j := by
  obtain ⟨s,hs,hd,he⟩ := h r
  have hv := Nat.mem_primeFactors.mp hr
  have hx : 0<x := by omega
  have hl := span_level_dvd hr hj
  have hh := Nat.div_pos (Nat.le_of_dvd hx hl) (Nat.pos_of_dvd_of_pos hl hx)
  by_contra! hu
  have he' := Nat.mul_div_cancel' hl
  rw [show x/spanLevel r j=1 by omega,Nat.mul_one] at he'
  rw [←he',spanLevel] at hd
  exact he (((prime_iff.mpr hv.1).factors _ ((prime_iff.mp hs).dvd_of_dvd_pow hd)).resolve_left
    (by have := hs.large;omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mixed
#print axioms A211384Rounding.JointMixed.proper
#print axioms A211384Rounding.JointMixed.level
