import A211384Track22FiniteOrbitCenterBudget

/-!
# An unconditional joint upper bound for slots from both prime sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.orbit_center_both (h : Peak p q z)
    (hl : ∀ r∈l, OrbitRow p z r) :
    slots p q z^l.card * orbitCharge z l ≤
      (∏ r∈l,Q r (p*(z/r))) * (∏ r∈l,Q r (q*(z/r))) := by
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  rw [orbitCharge,←Finset.prod_const,←Finset.prod_mul_distrib,
    ←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro r hr
  obtain ⟨hr,⟨x,hx⟩,he,_,_⟩ := hl r hr
  subst z
  have hv := hr.large
  have hx : 1<x := Nat.lt_of_mul_lt_mul_left (by rwa [Nat.mul_one] : r*1<r*x)
  rw [Nat.mul_div_cancel_left _ (by omega : 0<r)]
  exact le_trans (h.orbit_center_fee hv hx).le (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (q_pos (by omega) (Nat.mul_pos hq (by omega))) (Nat.gcd_dvd_right ..)))

theorem Peak.orbit_center_slots (h : Peak p q z)
    (hl : ∀ r∈l, OrbitRow p z r) (hk : 0<k)
    (hp : (∏ r∈l,r)^k<p) (hq : (∏ r∈l,r)^k<q) :
    (slots p q z^l.card * orbitCharge z l)^k < Q q z*Q p z := by
  have ht := Nat.pow_le_pow_left (h.orbit_center_both hl) k
  rw [Nat.mul_pow (∏ r∈l,Q r (p*(z/r)))] at ht
  have hn : ∀ r∈l, ¬2∣r ∧ r∣z := fun r hr=>⟨(hl r hr).2.2.2.2,(hl r hr).2.1⟩
  exact lt_of_le_of_lt ht (Nat.mul_lt_mul_of_lt_of_lt
    (h.orbit_center_joint hn hk hq) (h.symm.orbit_center_joint hn hk hp))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_both
#print axioms A211384Rounding.Peak.orbit_center_slots
