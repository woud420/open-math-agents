import A211384Track22FiniteOrbitCenterSource

/-!
# A residual shared across all rows is paid for once at their intersection
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {f : Nat→Nat}

theorem orbit_center_meet (hl : l.Nonempty)
    (hx : ∀ r∈l, 0<f r ∧ f r≤n) (hg : 0<d)
    (he : ∀ i, (∀ r∈l, i∣f r) → i∣d)
    (hu : 0<u) (hy : 0<y) (hn : ∀ r∈l,u∣residual (a (f r)) y)
    (hm : ∀ t, IsPrime t → ¬OrbitMeeting l f b t) :
    u∣residual (a d) y*mirrorAllowance b n := by
  have hd := Nat.pos_of_dvd_of_pos (residual_dvd (a d) y) (positive hg)
  have hh : 0<mirrorAllowance b n := origin_quad_positive b n
  apply (Nat.factorization_le_iff_dvd hu.ne' (Nat.mul_pos hd hh).ne').mp
  intro t
  rw [joint_value_mul hd hh,joint_value_residual (positive hg) hy,mirror_account]
  by_contra! ha
  have ht : IsPrime t := prime_iff.mpr (Nat.prime_of_mem_primeFactors (by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff];omega : t∈u.primeFactors))
  apply hm t ht
  refine orbit_center_source (k:=(a d).factorization t) hl ht hx hg le_rfl he ?_
  intro r hr
  have hh := positive (hx r hr).1
  have hv := joint_value_dvd hu (Nat.pos_of_dvd_of_pos (residual_dvd ..) hh) (hn r hr) t
  rw [joint_value_residual hh hy] at hv
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_center_meet
