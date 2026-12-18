import A211384Bit19Preserve

/-!
# Removing one prime from a family of simultaneous divisibilities
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Drop

/-- If a factor divides each quotient away from one prime q, then it
survives cancellation against the terms at those deletions. -/
theorem outside (hh : (d.primeFactors.erase q).Nonempty) (hv : a (2*d) ∣ C*M d)
    (hu : ∀ p∈d.primeFactors, p≠q →
      k∣mult p (d/p) ∨ k∣mult p (2*(d/p))) :
    k * basis d (d.primeFactors.erase q) ∣ C*M d := by
  have ht : ∀ p∈d.primeFactors, p≠q → k*a (d/p)∣a (2*d) := by
    intro p hp hne
    rcases hu p hp hne with h|h
    · have hh := Nat.mul_dvd_mul_right h (a (d/p))
      rw [←mult_eq,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)] at hh
      exact hh.trans (term_dvd (dvd_mul_left d 2))
    exact (Nat.mul_dvd_mul h (term_dvd (dvd_mul_left (d/p) 2))).trans
      (by rw [at_row hp (by decide : 0<2)])
  · obtain ⟨p,hp⟩ := hh
    obtain ⟨hne,he⟩ := Finset.mem_erase.mp hp
    have hk : k∣a (2*d) := (dvd_mul_right ..).trans (ht p he hne)
    apply dvd_trans _ hv
    rw [←Nat.dvd_div_iff_mul_dvd hk]
    apply Finset.lcm_dvd
    intro t ht'
    obtain ⟨hne',he'⟩ := Finset.mem_erase.mp ht'
    exact (Nat.dvd_div_iff_mul_dvd hk).mpr (ht t he' hne')

theorem below (hd : 0<d) (hq : q∈d.primeFactors) (hs : ¬q*q∣d) :
    M (d/q) ∣ basis d (d.primeFactors.erase q) := by
  apply from_cofactors (row_pos hq)
  intro p hp
  have hp' := Nat.dvd_of_mem_primeFactors hp
  have hq' := Nat.dvd_of_mem_primeFactors hq
  have he : p∈d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,hp'.trans (Nat.div_dvd_of_dvd hq'),hd.ne'⟩
  have hn : p≠q := by
    rintro rfl
    exact hs (Nat.mul_dvd_of_dvd_div hq' hp')
  have hv : d/q/p∣d/p := by
    rw [Nat.div_div_eq_div_mul,mul_comm,←Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd ((Nat.dvd_div_iff_mul_dvd
      (Nat.dvd_of_mem_primeFactors he)).mpr
        (by rw [mul_comm];exact Nat.mul_dvd_of_dvd_div hq' hp'))
  exact (term_dvd hv).trans (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hn,he⟩))

theorem extract (hd : 0<d) (hn : (d.primeFactors.erase q).Nonempty) (hq : q∈d.primeFactors) (hs : ¬q*q∣d)
    (hv : a (2*d) ∣ C*M d)
    (hu : ∀ p∈d.primeFactors, p≠q →
      k∣mult p (d/p) ∨ k∣mult p (2*(d/p))) :
    k∣C*weight (d/q) := by
  let Y := basis d (d.primeFactors.erase q)
  have hm : M d ∣ weight (d/q)*Y := by
    apply from_cofactors hd
    intro p hp
    by_cases h : p=q
    · subst p
      have hh := Nat.mul_dvd_mul_left (weight (d/q)) (below hd hq hs)
      rw [weight,Nat.div_mul_cancel (A211384Jump.modulus_all (row_pos hq))] at hh
      exact hh
    exact (Finset.dvd_lcm (f:=fun t => a (d/t)) (Finset.mem_erase.mpr ⟨h,hp⟩)).trans
      (dvd_mul_left ..)
  have h := (outside hn hv hu).trans (Nat.mul_dvd_mul_left C hm)
  rw [←mul_assoc] at h
  exact Nat.dvd_of_mul_dvd_mul_right (basis_pos (Finset.erase_subset ..)) h

end A211384Track20
#print axioms A211384Track20.outside
#print axioms A211384Track20.below
#print axioms A211384Track20.extract
