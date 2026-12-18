import A211384Odd25Strength

/-!
# The remaining modulus after accounting for two prime deletions
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}

def pairBase (p q z : ℕ) := (a (p*z)).lcm (a (q*z))
def pairCarry (p q z : ℕ) :=
  z.properDivisors.lcm (fun t => missing (a (p*q*t)) (pairBase p q z))

theorem pairBase_pos (hp : 0<p) (hq : 0<q) (hz : 0<z) : 0<pairBase p q z :=
  Nat.lcm_pos (pos _ (Nat.mul_pos hp hz)) (pos _ (Nat.mul_pos hq hz))

theorem pairBase_eq (p q z : ℕ) : pairBase p q z=factorL p q z*a z := by
  rw [pairBase,mult_eq p z,mult_eq q z,Nat.lcm_mul_right,factorL]

theorem pairCarry_dvd (hp : 0<p) (hq : 0<q) :
    pairCarry p q z∣k ↔ ∀ t ∈ z.properDivisors, a (p*q*t)∣pairBase p q z*k := by
  rw [pairCarry,Finset.lcm_dvd_iff]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  exact (lift_iff (pos _ (Nat.mul_pos (Nat.mul_pos hp hq)
    (Nat.pos_of_mem_properDivisors ht)))).symm

theorem pairBase_dvd (hp : p.Prime) (hq : q.Prime) (hz : 0<z) :
    pairBase p q z∣M (p*q*z) := by
  have h₁ : p*z<p*q*z := by
    rw [mul_right_comm]
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.mul_pos hp.pos hz)
  have h₂ : q*z<p*q*z := by
    rw [mul_assoc]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos hq.pos hz)
  apply Nat.lcm_dvd
  · exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
      ⟨by rw [mul_right_comm];exact dvd_mul_right ..,h₁⟩)
  exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
    ⟨by rw [mul_assoc];exact dvd_mul_left ..,h₂⟩)

/-- This also holds for repeated primes p=q and prime factors shared with z. -/
theorem pair_modulus (hp : p.Prime) (hq : q.Prime) (hz : 0<z) :
    M (p*q*z)=pairBase p q z*pairCarry p q z := by
  have h₀ := Nat.mul_pos hp.pos hq.pos
  have h₁ := Nat.mul_pos h₀ hz
  apply Nat.dvd_antisymm
  · apply A211384Drop.from_cofactors h₁
    intro r hr₀
    obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hr₀
    rcases hr.dvd_mul.mp hd with he|he
    · rcases hr.dvd_mul.mp he with he|he
      · have he' := (Nat.dvd_prime hp).mp he
        have he'' : r = p := he'.resolve_left hr.ne_one
        subst r
        rw [mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
        exact dvd_mul_of_dvd_left (Nat.dvd_lcm_right ..) _
      have he' := (Nat.dvd_prime hq).mp he
      have he'' : r = q := he'.resolve_left hr.ne_one
      subst r
      rw [mul_comm p q,mul_assoc,Nat.mul_div_cancel_left _ hq.pos]
      exact dvd_mul_of_dvd_left (Nat.dvd_lcm_left ..) _
    rw [Nat.mul_div_assoc _ he]
    exact (pairCarry_dvd hp.pos hq.pos).mp (dvd_refl _) _
      (Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd he,Nat.div_lt_self hz hr.one_lt⟩)
  obtain ⟨v,hv⟩ := pairBase_dvd hp hq hz
  rw [hv]
  apply Nat.mul_dvd_mul_left
  apply (pairCarry_dvd hp.pos hq.pos).mpr
  intro t ht
  obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp ht
  rw [←hv]
  exact Finset.dvd_lcm (f:=a) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left _ hd,Nat.mul_lt_mul_of_pos_left hl h₀⟩)

end A211384Track20
#print axioms A211384Track20.pair_modulus
