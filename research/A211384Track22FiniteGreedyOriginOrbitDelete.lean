import A211384Track22FiniteGreedyOriginOrbitEarlier

/-!
# The two deletion rows form a rectangle at their greatest common divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_orbit_delete (hz : 0<z) (hi : i∈originCaps p z)
    (hj : j∈originCaps p z) (hn : j≠i) :
    i=z/j*Nat.gcd i j ∧ j=z/i*Nat.gcd i j ∧
    z=(z/i)*(z/j)*Nat.gcd i j := by
  obtain ⟨⟨hi',hr⟩,_⟩ := (origin_caps_iff hz).mp hi
  obtain ⟨⟨hj',hs⟩,_⟩ := (origin_caps_iff hz).mp hj
  have hr' := Nat.zero_lt_of_lt hr.large
  have hs' := Nat.zero_lt_of_lt hs.large
  have hh := (Nat.coprime_primes (prime_iff.mp hr) (prime_iff.mp hs)).mpr
    (origin_caps_distinct hz hi hj hn.symm)
  obtain ⟨d,hd⟩ := hh.mul_dvd_of_dvd_of_dvd hi'.complement.2.1 hj'.complement.2.1
  have hx : i=z/j*d := Nat.eq_of_mul_eq_mul_left hr'
    (by rw [←Nat.mul_assoc,hi'.complement.2.2];exact hd)
  have hy : j=z/i*d := Nat.eq_of_mul_eq_mul_left hs'
    (by rw [←Nat.mul_assoc,Nat.mul_comm (z/j) (z/i),hj'.complement.2.2];exact hd)
  have he : Nat.gcd i j=d := by
    conv_lhs =>
      arg 1
      rw [hx]
    conv_lhs =>
      arg 2
      rw [hy]
    rw [Nat.gcd_mul_right,hh.symm.gcd_eq_one,Nat.one_mul]
  rw [he]
  exact ⟨hx,hy,hd⟩

theorem origin_orbit_delete_lower (hp : 0<p) (hz : 0<z) (hi : i∈originCaps p z)
    (hj : j∈originCaps p z) (hn : j≠i) :
    originOrbitQuot p i j ∣ Q (z/i) (p*Nat.gcd i j) := by
  have hj' := ((origin_caps_iff hz).mp hj).1.1.1
  have hy := (origin_orbit_delete hz hi hj hn).2.1
  rw [originOrbitQuot,residual_spec (positive (Nat.mul_pos hp hj'))]
  apply Nat.dvd_trans _ (Nat.mul_dvd_mul_left _ (divides (Nat.mul_dvd_mul_left p
    (Nat.gcd_dvd_left i j))))
  rw [quot,Nat.mul_left_comm (z/i),←hy]

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_delete
#print axioms A211384Rounding.origin_orbit_delete_lower
