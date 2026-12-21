import A211384Track22FiniteJointLossMildFoldExact

/-!
# The alternatives for an opposite prime above the second divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def JointMildGap (q z : Nat) :=
  ∃ p r s t u v,JointOrbit z p r s t u v ∧ r<q ∧ 13≤q ∧
    (s<q ∨ (q<31 ∧ q<2*p) ∨ p*r≤4*q)

theorem Peak.joint_mild_gap (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (ho : ¬2∣z) (hc : z.primeFactors.card≤6) :
    JointMildGap q z := by
  obtain ⟨p,r,s,t,u,v,o,hr,hq⟩ := h.joint_mild_gap_next hz hs hf hh hd ho hc
  refine ⟨p,r,s,t,u,v,o,hr,hq,?_⟩
  by_contra! he
  have hp := o.hl
  have h₀ := o.hr
  have h₁ := odd_prime_not_even h.pair.right (by omega)
  by_cases hq' : q<2*p
  · have h₂ := joint_tern_lower (h.span_double_six (by omega) ho hs hf hh) (by omega)
    exact h.joint_mild_gap_high hz hs hf hh hd o (by omega) (by omega) he.1 hq'
  have h₂ := joint_orbit_primes (joint_orbit_factor o.fp).prime (by omega)
  have h₃ := joint_orbit_primes (joint_orbit_factor o.fr).prime (by omega)
  have h₄ := joint_orbit_primes h.pair.right (by omega)
  have h₅ : 11≤r := by
    by_contra! hr'
    obtain rfl : p=5 := by omega
    omega
  by_cases hp' : p=5
  · subst p
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h.joint_fold_exact hz hs hf hh o
    omega
  obtain ⟨x,hx⟩ := (joint_orbit_factor o.fp).dvd
  subst z
  by_cases h₆ : 17≤q
  · exact h.joint_mild_gap_two hz hs hf hh hd o (by omega) hr he.1 h₆ h₅ he.2.2
  omega

theorem Peak.joint_mild_gap_descent (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : 6*Q q (z-1)≤Q q z*a (z-1)) (ho : ¬2∣z) (hc : z.primeFactors.card≤6)
    (he : ¬JointMildGap q z) (hn : ¬Nat.Prime z) : FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hn fun hf=>he (h.joint_mild_gap hz hs hf hh
    ((h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge hd)) ho hc)

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_mild_gap
#print axioms A211384Rounding.Peak.joint_mild_gap_descent
