import A211384Track22FiniteOrbitCenterSingle

/-!
# Jointly charging many missing prime powers to one opposite quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def orbitCharge (z : Nat) (l : Finset Nat) :=
  ∏ r∈l,Q r (z/r)

theorem Peak.orbit_center_charges (h : Peak p q z)
    (hl : ∀ r∈l, OrbitRow p z r)
    (hm : ∀ r∈l, ¬OrbitClash p q z r b) :
    slots p q z^l.card * orbitCharge z l ≤
      (∏ r∈l,Q r (p*(z/r))) * mirrorAllowance b (p*q*z)^l.card := by
  rw [orbitCharge,←Finset.prod_const,←Finset.prod_const,←Finset.prod_mul_distrib,
    ←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun r hr=>(h.orbit_center_single (hl r hr) (hm r hr)).le

theorem Peak.orbit_center_budget (h : Peak p q z)
    (hl : ∀ r∈l, OrbitRow p z r) (hk : 0<k) (hq : (∏ r∈l,r)^k<q)
    (hm : ∀ r∈l, ¬OrbitClash p q z r b) :
    (slots p q z^l.card * orbitCharge z l)^k <
      Q q z * mirrorAllowance b (p*q*z)^(l.card*k) := by
  have ht := Nat.pow_le_pow_left (h.orbit_center_charges hl hm) k
  rw [Nat.mul_pow (∏ r∈l,Q r (p*(z/r))),←Nat.pow_mul] at ht
  refine lt_of_le_of_lt ht (Nat.mul_lt_mul_of_pos_right
    (h.orbit_center_joint ?_ hk hq) (Nat.pow_pos (origin_quad_positive b (p*q*z))))
  intro r hr
  exact ⟨(hl r hr).2.2.2.2,(hl r hr).2.1⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_charges
#print axioms A211384Rounding.Peak.orbit_center_budget
