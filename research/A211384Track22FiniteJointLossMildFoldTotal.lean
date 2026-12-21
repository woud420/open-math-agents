import A211384Track22FiniteJointLossMildFoldExtra

/-!
# All pairings at a least factor of five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointOrbit.mild_fold_total (o : JointOrbit (5*x) 5 r s t u v)
    (h : Prior n) (hx : 0<x) (hn : 5*x≤n)
    (hr : JointFoldRow x r) (hs : JointFoldRow x s) (ht : JointFoldRow x t)
    (hu : JointFoldRow x u) (hv : JointFoldRow x v)
    (hc : JointFoldCase r s t u v) (hb : v≤99) :
    JointFoldPaid x r s t u v := by
  have hr₀ := o.hr
  have hs₀ := o.hs
  have ht₀ := o.ht
  have hu₀ := o.hu
  have hv₀ := o.hv
  have hr' := odd_prime_not_even (joint_orbit_factor o.fr).prime (by omega)
  have hs' := odd_prime_not_even (joint_orbit_factor o.fs).prime (by omega)
  have ht' := odd_prime_not_even (joint_orbit_factor o.ft).prime (by omega)
  have hu' := odd_prime_not_even (joint_orbit_factor o.fu).prime (by omega)
  have hv' := odd_prime_not_even (joint_orbit_factor o.fv).prime (by omega)
  have hr₁ : (11≤r ∨ r=7) ∧ r≠15 ∧ 11≤s ∧ 13≤t := by
    have pr := joint_orbit_primes (joint_orbit_factor o.fr).prime (by omega)
    have ps := joint_orbit_primes (joint_orbit_factor o.fs).prime (by omega)
    omega
  rcases hc with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb,hc⟩|⟨ha,hb⟩|ha|ha|ha
  · exact h.joint_fold_first hx hn hr hs ht hu hv hr' ht' hu' (by omega) (by omega)
      (by omega) (by omega) hu₀ (by omega) ha hb
  · exact (h.joint_fold_first hx hn hr hs ht hv hu hr' ht' hv' (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) ha hb).swap
  · exact h.joint_fold_second hx hn hr hs ht hu hv hs' hr₁.1 hs₀ hb ha hu₀ hc
  · exact h.joint_fold_third hx hn hr hs ht hv ht' hr₁.1 hr₁.2.1 ha ht₀ hu₀ hb (by omega)
  · exact h.joint_fold_extra hx hn hr hs ht hu hv ha
  · exact h.joint_fold_edge hx hn hr hs ht hu hv ha
  exact h.joint_fold_last hx hn hr hs ht hu hv ha ht' hr₁.1 hs₀ ht₀

end A211384Rounding
#print axioms A211384Rounding.JointOrbit.mild_fold_total
