import A211384Track22FiniteGreedyOriginOct

/-!
# Three pairs of projected ternary deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option maxHeartbeats 900000 in
theorem OriginOct.mild (o : OriginOct z p r s t u v w y) (hp : p=5 ∨ p=7) :
    JointMildPair p s v r ∧ JointMildPair p t u s ∧ JointMildPair p w y t := by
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
  refine ⟨joint_mild_first hp hr hs hv o.hr o.hs (by omega) (by omega) (by omega),
    joint_mild_second hp hr hs ht hu o.hr o.hs o.ht o.hu,?_⟩
  have h₁₁ := o.hw
  have h₁₂ := o.hy
  have h₁₃ := joint_orbit_primes (joint_orbit_factor o.fw).prime (by omega)
  have h₁₄ := joint_orbit_primes (joint_orbit_factor o.fy).prime (by omega)
  rcases hp with rfl|rfl
  · exact ⟨5,5,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩
  exact ⟨7,7,by decide,by decide,by decide,by decide,by decide,by omega,by omega,by omega,by omega⟩


theorem origin_oct_main {A B C D E F G H I R S T U V W L Y : Nat}
    (ht : 0<T) (hu : 11≤U) (hv : 11≤V) (hw : 11≤W) (hl : 1≤L) (hs : 0<S)
    (ha : A≤B*C*D*E*F*G*H*I) (hb : I≤Y) (hc : B*R≤Y)
    (hd : C*S*(F*V)≤Y*R) (he : D*T*(E*U)≤Y*S) (hf : G*W*(H*L)≤Y*T) :
    1296*A≤Y^5 := by
  have h₁ : 1296≤U*V*W*L := le_trans (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu hv) hw) hl)
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hd he) (Nat.mul_le_mul hf hb)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hs ht)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ ha))
  exact le_trans (le_of_eq (by ac_rfl)) (le_trans (Nat.mul_le_mul_left B h₂)
    (le_trans (le_of_eq (by ac_rfl)) (le_trans
      (Nat.mul_le_mul_right (Y*Y*Y*Y*S*T) hc) (le_of_eq (by ring)))))

end A211384Rounding
#print axioms A211384Rounding.OriginOct.mild
#print axioms A211384Rounding.origin_oct_main
