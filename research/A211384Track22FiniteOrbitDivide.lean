import A211384Track22FiniteOrbitPriceDescent
import A211384Track22FiniteRungBand

/-!
# Removing the shared divisor at an arbitrary prime before counting the other deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitShares (r x : Nat) := ∏ s∈x.primeFactors.erase r, Q r (x/s)

theorem orbit_shares_dvd (hp : IsPrime r) (hx : 0<x) :
    modulus (r*x)∣orbitShares r x*a x := by
  have hv := hp.large
  by_contra! he
  obtain ⟨s,i,hs,hi,hu⟩ := missing_modulus he
  apply hu
  have hs' := hs.large
  by_cases ht : s=r
  · subst s
    rw [←Nat.mul_left_cancel (by omega : 0<r) hi]
    exact Nat.dvd_mul_left ..
  obtain ⟨j,hj⟩ := (hs.coprime_of_not_dvd (fun hd=>ht
    ((hp.factors s hd).resolve_left (by omega)))).dvd_of_dvd_mul_left
    (show s∣r*x from ⟨i,hi⟩)
  have hf : s∈x.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp hs,⟨j,hj⟩,by omega⟩
  have hd := (Nat.mem_primeFactors.mp hf).2.1
  have hh : x/s=j := by rw [hj,Nat.mul_div_cancel_left _ (by omega)]
  have he : i=r*(x/s) := Nat.mul_left_cancel (by omega : 0<s) (by
    rw [hh,←hi,hj,Nat.mul_left_comm])
  rw [he,←quot r]
  exact Nat.mul_dvd_mul
    (Finset.dvd_prod_of_mem (fun d=>Q r (x/d)) (Finset.mem_erase.mpr ⟨ht,hf⟩))
    (divides (Nat.div_dvd_of_dvd hd))

theorem orbit_shares_bound (hp : IsPrime r) (hx : 0<x) :
    modulus (r*x)≤orbitShares r x*a x :=
  Nat.le_of_dvd (Nat.mul_pos (Finset.prod_pos fun _ hs=>q_pos (Nat.zero_lt_of_lt hp.large)
    (tie_mass_div (Finset.mem_erase.mp hs).2).1) (positive hx)) (orbit_shares_dvd hp hx)

end A211384Rounding
#print axioms A211384Rounding.orbit_shares_dvd
#print axioms A211384Rounding.orbit_shares_bound
