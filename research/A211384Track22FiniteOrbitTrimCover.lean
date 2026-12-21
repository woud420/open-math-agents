import A211384Track22FiniteOrbitTrimRun

/-!
# Charging only the greedy multipliers outside the chosen family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S : Finset Nat}

def orbitTrimGcd (q z : Nat) (S : Finset Nat) :=
   ∏ r∈S,Nat.gcd (a (q*(z/r))) (a z)

theorem orbit_trim_cover (hq : 0<q) (hz : 0<z) (hs : S⊆z.primeFactors)
    (hd : Q q z∣t*(∏ r∈S,cofaceFree q z (z/r))) (ht : 0<t) :
    a (q*z)*orbitTrimGcd q z S≤t*a z*(∏ r∈S,a (q*(z/r))) := by
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ht (positive hz))
    (Finset.prod_pos fun r hr=>positive (Nat.mul_pos hq (tie_mass_div (hs hr)).1)))
  have h₀ := Nat.mul_dvd_mul_right hd (a z)
  rw [quot,Nat.mul_right_comm t] at h₀
  have h₁ := Nat.mul_dvd_mul_right h₀ (orbitTrimGcd q z S)
  rw [Nat.mul_assoc (t*a z),orbitTrimGcd,←Finset.prod_mul_distrib] at h₁
  simpa only [orbitTrimGcd,cofaceFree,residual_mul] using h₁

def orbitTrimRows (q z : Nat) (S : Finset Nat) :=
  tieSupply q z (a z*(∏ r∈S,cofaceFree q z (z/r)))

def orbitTrimFuel (q z : Nat) (S : Finset Nat) :=
  tieGreedy q (orbitTrimRows q z S)

theorem orbit_trim_supply (hq : IsPrime q) (hz : 0<z) (he : a (q*z)=modulus (q*z)) :
    Q q z∣orbitTrimFuel q z S*(∏ r∈S,cofaceFree q z (z/r)) := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive hz)
  rw [quot,he,Nat.mul_right_comm,Nat.mul_assoc]
  exact tie_supply_dvd hq hz (Nat.dvd_mul_right ..)

theorem orbit_trim_pos (hq : 0<q) : 0<orbitTrimFuel q z S :=
  tie_greedy_pos hq fun _ hi=>(tie_supply_iff.mp hi).1

end A211384Rounding
#print axioms A211384Rounding.orbit_trim_cover
#print axioms A211384Rounding.orbit_trim_supply
#print axioms A211384Rounding.orbit_trim_pos
