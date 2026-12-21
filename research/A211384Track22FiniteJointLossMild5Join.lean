import A211384Track22FiniteJointLossMild5Triple

/-!
# Taking either the pair or the triple with the common intersection
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointOrbit.mild5_join (o : JointOrbit (p*x) p r s t u v)
    (h : Prior n) (hx : 0<x) (hn : p*x≤n) :
    ∃ q, (q=5 ∨ p=5 ∧ q=1) ∧ 0<q ∧ q<p ∧
      (JointMild5Total p q x r u v ∨ JointMild5Triple p q x r t u v) := by
  have hp := (joint_orbit_factor o.fp).prime
  have h₀ := o.hl
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  obtain ⟨hr,dr,_⟩ := joint_mild_x hp (Finset.mem_erase.mpr ⟨by omega,o.fr⟩)
  obtain ⟨ht,dt,_⟩ := joint_mild_x hp (Finset.mem_erase.mpr ⟨by omega,o.ft⟩)
  obtain ⟨hu,du,_⟩ := joint_mild_x hp (Finset.mem_erase.mpr ⟨by omega,o.fu⟩)
  obtain ⟨hv,dv,_⟩ := joint_mild_x hp (Finset.mem_erase.mpr ⟨by omega,o.fv⟩)
  have he := o.mild5_line
  have hl : 17≤u := by rcases he with h|h|h|h|h|h <;> omega
  have hk (q : Nat) (hq : 0<q) (h₆ : JointMild5Pair p q r u v) :
      JointMild5Total p q x r u v := by
    have h₇ := joint_mild_div dr du hr hu (by omega) hx
    have h₈ := joint_mild_div du dv hu hv (by omega) hx
    have h₉ := joint_mild_div dv du hv hu (by omega) hx
    exact h.joint_mild5_pair hx hn dr du dv
      (odd_prime_not_even (prime_iff.mpr hr) (by omega)) h₀ h₁
      (lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ hq)) (by omega) (by omega) h₆
  by_cases hp' : p=5
  · subst p
    exact ⟨1,.inr ⟨rfl,rfl⟩,by decide,by decide,.inl (hk _ (by decide) (joint_mild5_five he))⟩
  refine ⟨5,.inl rfl,by decide,by omega,?_⟩
  by_cases hp₀ : p=7
  · subst p
    rcases joint_mild5_seven he h₁ with h₆|⟨rfl,hu',hv'⟩
    · exact .inl (hk _ (by decide) h₆)
    have hs := joint_orbit_primes (joint_orbit_factor o.fs).prime (by omega)
    have ht := joint_orbit_primes (prime_iff.mpr ht) (by omega)
    exact .inr (h.joint_mild5_triple hx hn dr dt du dv (by omega) hu' hv')
  apply Or.inl
  apply hk _ (by decide)
  by_cases ht' : 29≤p
  · exact joint_mild5_far he h₁ ht'
  have := joint_orbit_primes hp h₀
  exact joint_mild5_near he h₁ (by omega)

end A211384Rounding
#print axioms A211384Rounding.JointOrbit.mild5_join
