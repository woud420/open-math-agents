import A211384Track22FiniteGreedyOriginSevenTriple

/-!
# The size of the seven-prime base and the first seven primes in each row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originPackSevenPrimes (r : Nat) :=
  r=7 ∨ r=11 ∨ r=13 ∨ r=17 ∨ r=19 ∨ r=23 ∨ r=29 ∨ r=31 ∨
  r=37 ∨ r=41 ∨ r=43 ∨ r=47 ∨ r=53 ∨ 59≤r

theorem origin_pack_primes (hr : IsPrime r) (hl : 7≤r) : originPackSevenPrimes r := by
  by_cases hh : 59≤r
  · unfold originPackSevenPrimes;omega
  have ho := odd_prime_not_even hr (by omega)
  have := joint_orbit_primes hr (by omega)
  have h' : r=39 ∨ r=45 ∨ r=49 ∨ r=51 ∨ r=55 ∨ r=57 ∨ originPackSevenPrimes r := by
    unfold originPackSevenPrimes;omega
  rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|he
  all_goals first | assumption | exact False.elim ((by decide : ¬Nat.Prime _) (prime_iff.mp hr))

theorem OriginSept.size (o : OriginSept z 7 r s t u v w) :
    200000000≤z ∧ 2000000≤z/w ∧ 2000000≤z/v := by
  have hr := joint_orbit_factor o.fr
  have hs := joint_orbit_factor o.fs
  have ht := joint_orbit_factor o.ft
  have hu := joint_orbit_factor o.fu
  have hv := joint_orbit_factor o.fv
  have hw := joint_orbit_factor o.fw
  have hp := joint_orbit_factor o.fp
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := o.hw
  have hz := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp o.fp).2.2
  have hb : 7*(r*(s*(t*(u*(v*w)))))∣z := by
    apply (hp.coprime hr (by omega) |>.mul_right ((hp.coprime hs (by omega)).mul_right
      ((hp.coprime ht (by omega)).mul_right ((hp.coprime hu (by omega)).mul_right
      ((hp.coprime hv (by omega)).mul_right (hp.coprime hw (by omega))))))).mul_dvd_of_dvd_of_dvd hp.dvd
    apply ((hr.coprime hs (by omega)).mul_right ((hr.coprime ht (by omega)).mul_right
      ((hr.coprime hu (by omega)).mul_right ((hr.coprime hv (by omega)).mul_right
      (hr.coprime hw (by omega)))))).mul_dvd_of_dvd_of_dvd hr.dvd
    apply ((hs.coprime ht (by omega)).mul_right ((hs.coprime hu (by omega)).mul_right
      ((hs.coprime hv (by omega)).mul_right (hs.coprime hw (by omega))))).mul_dvd_of_dvd_of_dvd hs.dvd
    apply ((ht.coprime hu (by omega)).mul_right ((ht.coprime hv (by omega)).mul_right
      (ht.coprime hw (by omega)))).mul_dvd_of_dvd_of_dvd ht.dvd
    apply ((hu.coprime hv (by omega)).mul_right (hu.coprime hw (by omega))).mul_dvd_of_dvd_of_dvd hu.dvd
    exact (hv.coprime hw (by omega)).mul_dvd_of_dvd_of_dvd hv.dvd hw.dvd
  have ha := Nat.le_of_dvd hz hb
  have := joint_orbit_primes hr.prime (by omega)
  have := joint_orbit_primes hs.prime (by omega)
  have := joint_orbit_primes ht.prime (by omega)
  have := joint_orbit_primes hu.prime (by omega)
  have := joint_orbit_primes hv.prime (by omega)
  have := joint_orbit_primes hw.prime (by omega)
  have hj := Nat.mul_le_mul_left 7 (Nat.mul_le_mul (by omega : 11≤r)
    (Nat.mul_le_mul (by omega : 13≤s) (Nat.mul_le_mul (by omega : 17≤t)
      (Nat.mul_le_mul (by omega : 19≤u) (Nat.mul_le_mul_right w (by omega : 23≤v))))))
  have hk := le_trans hj ha
  have hh : 2000000≤z/w := (Nat.le_div_iff_mul_le (by omega : 0<w)).mpr (by omega)
  exact ⟨by omega,hh,le_trans hh (Nat.div_le_div_left h₆.le (by omega))⟩

end A211384Rounding
#print axioms A211384Rounding.origin_pack_primes
#print axioms A211384Rounding.OriginSept.size
