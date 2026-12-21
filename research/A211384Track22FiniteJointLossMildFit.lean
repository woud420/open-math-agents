import A211384Track22FiniteJointLossMildMoves

/-!
# The projected product of two deletions with a diameter constraint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.joint_mild_fit (h : Prior n) (hx : 0<x) (hn : p*x≤n)
    (hp : IsPrime p) (hi : i∈(p*x).primeFactors.erase p)
    (hj : j∈(p*x).primeFactors.erase p) (hd : d∈(p*x).primeFactors.erase p)
    (hi' : p< i) (hj' : i<j) (he : JointMildPair p i j d) :
    jointMildRise p x i*jointMildRise p x j≤a (p*x-1)*a (jointMildAt x d) := by
  obtain ⟨k,m,h₁,h₂,ho,ha,hb,hc,hf,hg,hh⟩ := he
  obtain ⟨hi₀,hi₁,_⟩ := joint_mild_x hp hi
  obtain ⟨hj₀,hj₁,_⟩ := joint_mild_x hp hj
  have h₃ := joint_mild_div hi₁ hj₁ hi₀ hj₀ hj'.ne hx
  have h₄ := joint_mild_div hj₁ hi₁ hj₀ hi₀ hj'.ne' hx
  exact h.joint_mild_pair hx hn hi₁ hj₁ (joint_mild_x hp hd).2.1 h₁ h₂ ho ha hb
    hc hf hg hh (by omega) (by omega)

set_option maxHeartbeats 900000 in
theorem JointOrbit.mild (o : JointOrbit z p r s t u v) (hp : p=5 ∨ p=7) :
    JointMildPair p s v r ∧ JointMildPair p t u s := by
  have hr := (Nat.mem_primeFactors.mp o.fr).1
  have hs := (Nat.mem_primeFactors.mp o.fs).1
  have ht := (Nat.mem_primeFactors.mp o.ft).1
  have hu := (Nat.mem_primeFactors.mp o.fu).1
  have hv := (Nat.mem_primeFactors.mp o.fv).1
  refine ⟨joint_mild_first hp hr hs hv o.hr o.hs ?_ ?_ ?_,
    joint_mild_second hp hr hs ht hu o.hr o.hs o.ht o.hu⟩
  all_goals
    have h₁ := o.hr
    have h₂ := o.hs
    have h₃ := o.ht
    have h₄ := o.hu
    have h₅ := o.hv
    have h₆ := joint_orbit_primes (prime_iff.mpr hr) (by omega)
    have h₇ := joint_orbit_primes (prime_iff.mpr hs) (by omega)
    have h₈ := joint_orbit_primes (prime_iff.mpr ht) (by omega)
    have h₉ := joint_orbit_primes (prime_iff.mpr hu) (by omega)
    have h₁₀ := joint_orbit_primes (prime_iff.mpr hv) (by omega)
    have := odd_prime_not_even (prime_iff.mpr hs) (by omega)
    have := odd_prime_not_even (prime_iff.mpr ht) (by omega)
    have := odd_prime_not_even (prime_iff.mpr hu) (by omega)
    have := odd_prime_not_even (prime_iff.mpr hv) (by omega)
    omega

end A211384Rounding
#print axioms A211384Rounding.Prior.joint_mild_fit
#print axioms A211384Rounding.JointOrbit.mild
