import A211384Track22FiniteOrbitShareCost

/-!
# A variable cost for prime deletions admitting repeated quotient comparisons
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitTax (r x t s : Nat) :=
  if 1<x/s ∧ 3*rungStretch r t≤r*s then 1 else t

def orbitWeight (r x t : Nat) := ∑ s∈x.primeFactors.erase r, orbitTax r x t s

theorem Prior.orbit_tax (h : Prior n) (hp : IsPrime r) (hw : w<n)
    (he : r*x≤3*w) (hs : s∈x.primeFactors) (hv : 3≤s) :
    Q r (x/s)^t≤a w^orbitTax r x t s := by
  have ht := positive (tie_mass_div hs).1
  unfold orbitTax
  split
  · rename_i hc
    rw [Nat.pow_one]
    exact le_trans (Nat.le_mul_of_pos_right _ ht)
      (h.orbit_share_cost hp hw he hs hc.1 hc.2)
  exact Nat.pow_le_pow_left (le_trans (Nat.le_mul_of_pos_right _ ht)
    (orbit_share_basic he hs hv)) _

theorem Prior.orbit_weight (h : Prior n) (hp : IsPrime r) (hx : 0<x) (hw : w<n)
    (he : r*x≤3*w) (ho : ∀ s∈x.primeFactors.erase r, 3≤s) :
    modulus (r*x)^t≤a w^orbitWeight r x t*a x^t := by
  apply le_trans (Nat.pow_le_pow_left (orbit_shares_bound hp hx) _)
  rw [Nat.mul_pow,orbitShares,←Finset.prod_pow,orbitWeight,←Finset.prod_pow_eq_pow_sum]
  exact Nat.mul_le_mul_right _ (Finset.prod_le_prod' fun s hs=>
    h.orbit_tax hp hw he (Finset.mem_erase.mp hs).2 (ho s hs))

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_tax
#print axioms A211384Rounding.Prior.orbit_weight
