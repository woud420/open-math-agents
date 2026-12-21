import A211384Track22FiniteOrbitGain

/-!
# Accumulation whenever a power of one fifth the available slots covers the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_power_gain (hy : 36≤y) (ht : 2≤t) (hj : 5*b≤j)
    (hm : m≤j) (hg : y≤b^t) :
    ∃ u, 2≤u ∧ u≤j ∧ y*((y+1+3*u)*m)^t≤(u*y*j)^t := by
  let c := min b (y/5)
  have hc : y≤c^t := by
    unfold c
    rcases Nat.le_total b (y/5) with h|h
    · rwa [min_eq_left h]
    rw [min_eq_right h]
    have := Nat.mul_le_mul_right (y/5) (by omega : 6≤y/5)
    rw [←sq] at this
    exact le_trans (by omega : y≤(y/5)^2) (Nat.pow_le_pow_right (by omega) (by omega))
  have hc' : 1<c := by
    by_contra! ha
    have := Nat.pow_le_pow_left ha t
    rw [one_pow] at this
    omega
  have hl : c≤y/5 := min_le_right _ _
  have hb : c≤b := min_le_left _ _
  refine ⟨5*c,by omega,by omega,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right _ hc)
  rw [←Nat.mul_pow,←Nat.mul_assoc]
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul _ hm
  rw [Nat.mul_comm 5,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end A211384Rounding
#print axioms A211384Rounding.orbit_power_gain
