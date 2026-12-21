import A211384Track22FiniteJointLossMild7Total

/-!
# Combining the pair estimate with the projected modulus products
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointOrbit.mild7_upper (o : JointOrbit (5*x) 5 r s t u v) (h : Prior n)
    (hx : 0<x) (hn : 5*x≤n) (hm : a (5*x)=modulus (5*x))
    (ha : a (2*(5*x))=modulus (2*(5*x))) (hb : a (7*(5*x))=modulus (7*(5*x))) :
    17^5*(a (2*(5*x))*a (7*(5*x))*a x)≤a (5*x-1)^6*(a (2*x)*a (7*x)) := by
  have hp := (joint_orbit_factor o.fp).prime
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  let e := (5*x).primeFactors.erase 5
  have hr : r∈e := Finset.mem_erase.mpr ⟨h₁.ne',o.fr⟩
  have hs : s∈e := Finset.mem_erase.mpr ⟨by omega,o.fs⟩
  have ht : t∈e := Finset.mem_erase.mpr ⟨by omega,o.ft⟩
  have hu : u∈e := Finset.mem_erase.mpr ⟨by omega,o.fu⟩
  have hv : v∈e := Finset.mem_erase.mpr ⟨by omega,o.fv⟩
  have hl : 17≤u := by rcases o.mild5_line with h|h|h|h|h|h <;> omega
  have hi {i j : Nat} (h₆ : i∈e) (h₇ : j∈e) (he : i≠j) (hk : 17≤j) :
      JointMild7Index x i := by
    obtain ⟨pi,di,_⟩ := joint_mild_x hp h₆
    obtain ⟨pj,dj,_⟩ := joint_mild_x hp h₇
    exact ⟨di,le_trans hk (joint_mild_div di dj pi pj he hx)⟩
  have hh := h.joint_mild7_total hx hn o (hi hr hu (by omega) hl)
    (hi hs hu (by omega) hl) (hi ht hu (by omega) hl)
    (hi hu hv (by omega) (by omega)) (hi hv hu (by omega) hl)
  have h₆ := Nat.mul_le_mul (joint_mild_cover hp twoPrime hx hm ha)
    (joint_mild7_cover hp sevenPrime hx hm hb)
  rw [Nat.mul_mul_mul_comm,←Finset.prod_mul_distrib,o.hset,
    Finset.erase_insert (by simp;omega)] at h₆
  repeat rw [Finset.prod_insert (by simp;omega)] at h₆
  rw [Finset.prod_singleton] at h₆
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₆))
  unfold jointMild7Weight at hh
  exact le_trans (le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right _ hh)

end A211384Rounding
#print axioms A211384Rounding.JointOrbit.mild7_upper
