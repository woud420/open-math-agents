import A211384Track22FiniteGreedyOriginSeptPrime

/-!
# Fitting the first two projected pairs and pricing the last deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 900000 in
theorem OriginSept.mild (o : OriginSept z p r s t u v w) (hp : p=5 ∨ p=7) :
    JointMildPair p s v r ∧ JointMildPair p t u s := by
  have hr := (Nat.mem_primeFactors.mp o.fr).1
  have hs := (Nat.mem_primeFactors.mp o.fs).1
  have ht := (Nat.mem_primeFactors.mp o.ft).1
  have hu := (Nat.mem_primeFactors.mp o.fu).1
  have hv := (Nat.mem_primeFactors.mp o.fv).1
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  have h₆ := joint_orbit_primes (prime_iff.mpr hr) (by omega)
  have h₇ := joint_orbit_primes (prime_iff.mpr hs) (by omega)
  have h₈ := joint_orbit_primes (prime_iff.mpr ht) (by omega)
  have h₉ := joint_orbit_primes (prime_iff.mpr hu) (by omega)
  have h₁₀ := joint_orbit_primes (prime_iff.mpr hv) (by omega)
  have := odd_prime_not_even (prime_iff.mpr hs) (by omega)
  have := odd_prime_not_even (prime_iff.mpr ht) (by omega)
  have := odd_prime_not_even (prime_iff.mpr hu) (by omega)
  have := odd_prime_not_even (prime_iff.mpr hv) (by omega)
  exact ⟨joint_mild_first hp hr hs hv o.hr o.hs (by omega) (by omega) (by omega),
    joint_mild_second hp hr hs ht hu o.hr o.hs o.ht o.hu⟩

theorem origin_sept_main {A B C D E F G H R S T U V Y : Nat}
    (ht : 11≤T) (hu : 11≤U) (hv : 11≤V) (hs : 0<S)
    (ha : A≤B*C*D*E*F*G*H) (hb : H≤Y) (hc : B*R≤Y)
    (hd : C*S*(F*V)≤Y*R) (he : D*T*(E*U)≤Y*S) (hf : G≤Y) :
    1296*A≤Y^5 := by
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul ht hu) hv
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hd he) (Nat.mul_le_mul hf hb)
  apply Nat.le_of_mul_le_mul_right _ hs
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_trans (by decide) h₁) ha))
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul_left B h₂)
    (le_trans (le_of_eq (by ac_rfl)) (le_trans
      (Nat.mul_le_mul_right (Y*Y*Y*Y*S) hc) (le_of_eq (by ring)))))

end A211384Rounding
#print axioms A211384Rounding.OriginSept.mild
#print axioms A211384Rounding.origin_sept_main
