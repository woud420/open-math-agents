import A211384Track22FiniteGreedyOriginOrbitCycle

/-!
# Power scale for each prime in the chosen component
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originOrbitPower (z b t e : Nat) :=
  (Nat.lcmUpto b).factorization t + (e-1)/(4*(z.log2+3)) + 1

theorem origin_orbit_power (z b t : Nat) (he : 0<k) :
    4*((z.log2+3)*(originOrbitPower z b t k-1)) <
        4*(originOrbitSpan (Nat.lcmUpto b) z).factorization t + k ∧
    k ≤ 4*((z.log2+3)*originOrbitPower z b t k) := by
  have hv := Nat.mul_div_le (k-1) (4*(z.log2+3))
  have hu := Nat.mod_lt (k-1) (by omega : 0<4*(z.log2+3))
  have hw := Nat.mod_add_div (k-1) (4*(z.log2+3))
  rw [Nat.mul_assoc] at hv hw
  rw [originOrbitPower,originOrbitSpan,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.add_sub_cancel,show z.log2+1+2=z.log2+3 by omega,Nat.mul_add (z.log2+3),
    Nat.mul_add (z.log2+3),Nat.mul_add (z.log2+3),Nat.mul_one]
  omega

theorem origin_orbit_large (z b k : Nat) (ht : IsPrime t) :
    b<t^originOrbitPower z b t k := by
  by_contra! he
  have hv := tie_lcm_dvd (Nat.pow_pos (Nat.zero_lt_of_lt ht.large)) he
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization (Nat.lcmUpto_pos b).ne',
    originOrbitPower] at hv
  exact Nat.not_le_of_gt (Nat.lt_succ_of_le (Nat.le_add_right ..)) hv

theorem origin_orbit_part_sub (x j : Nat) (f : Nat→Nat) (hx : 0<x) :
    originOrbitPart f j x ∣ x := by
  apply Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ x.primeFactors))
  exact dvd_of_eq (Nat.prod_primeFactors_pow_factorization hx.ne').symm

theorem origin_orbit_part_chosen {f : Nat→Nat} (ht : IsPrime t)
    (hh : t∣originOrbitPart f j x) : f t=j := by
  by_contra hn
  apply (prime_iff.mp ht).coprime_iff_not_dvd.mp _ hh
  apply Nat.coprime_prod_right_iff.mpr
  intro s hs
  obtain ⟨hv,he⟩ := Finset.mem_filter.mp hs
  exact ((Nat.coprime_primes (prime_iff.mp ht) (Nat.mem_primeFactors.mp hv).1).mpr
    (by rintro rfl;exact hn he)).pow_right _

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_power
#print axioms A211384Rounding.origin_orbit_large
#print axioms A211384Rounding.origin_orbit_part_sub
#print axioms A211384Rounding.origin_orbit_part_chosen
