import A211384Track22FiniteJointLossMild11Row

/-!
# A lower bound for the common denominator at every index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_mild11_short (hi : JointMild7Index x i)
    (hb : 0<b) (hq : p*b<q) (hh : i<q) :
    17*jointMild11Pair p q x b i≤a (q*(p*(x/i))) := by
  have h₀ := hi.2
  have h₁ := Nat.mul_le_mul_right (x/i) hq.le
  rw [Nat.mul_assoc p b] at h₁
  unfold jointMild11Pair jointMild7Q
  rw [if_neg hh.ne,Nat.mul_comm 17,Nat.mul_comm (jointMildQ _ _ _ _),Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (joint_mild7_index_pos hi hb)))
  unfold jointMildQ
  rw [quot,Nat.mul_left_comm q]
  exact le_trans (Nat.mul_le_mul_left _ (term_mono h₁)) (quot ..).le

theorem JointOrbit.mild11_rungs (o : JointOrbit (p*x) p r s t u v) (hx : 0<x) :
    JointMild7Index x r ∧ JointMild7Index x s ∧ JointMild7Index x t ∧
    JointMild7Index x u ∧ JointMild7Index x v := by
  have hl := o.hl
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have hk : 17≤u := by
    have hr := joint_orbit_primes (joint_orbit_factor o.fr).prime (by omega)
    have hs := joint_orbit_primes (joint_orbit_factor o.fs).prime (by omega)
    have ht := joint_orbit_primes (joint_orbit_factor o.ft).prime (by omega)
    have hu := joint_orbit_primes (joint_orbit_factor o.fu).prime (by omega)
    omega
  have hi {i j : Nat} (h₆ : i∈(p*x).primeFactors) (h₇ : j∈(p*x).primeFactors)
      (he : i≠j) (hi : i≠p) (hj : j≠p) (hk : 17≤j) :
      JointMild7Index x i := by
    have hp := (joint_orbit_factor o.fp).prime
    obtain ⟨pi,di,_⟩ := joint_mild_x hp (Finset.mem_erase.mpr ⟨hi,h₆⟩)
    obtain ⟨pj,dj,_⟩ := joint_mild_x hp (Finset.mem_erase.mpr ⟨hj,h₇⟩)
    exact ⟨di,le_trans hk (joint_mild_div di dj pi pj he hx)⟩
  exact ⟨hi o.fr o.fu (by omega) (by omega) (by omega) hk,
    hi o.fs o.fu (by omega) (by omega) (by omega) hk,
    hi o.ft o.fu (by omega) (by omega) (by omega) hk,
    hi o.fu o.fv (by omega) (by omega) (by omega) (by omega),
    hi o.fv o.fu (by omega) (by omega) (by omega) hk⟩

end A211384Rounding
#print axioms A211384Rounding.joint_mild11_short
#print axioms A211384Rounding.JointOrbit.mild11_rungs
