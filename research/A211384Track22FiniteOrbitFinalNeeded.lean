import A211384Track22FiniteOrbitFinalPrimary

/-!
# Each of the two exclusive factors exceeds the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitNeeded (q z t s : Nat) := residual (residual (Q q z) t) (cofaceFree q z (z/s))

theorem Peak.orbit_final_needed (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*a (z-1)<a (z-1)^(i-2))
    (hr : r∈z.primeFactors) (hv : s∈z.primeFactors)
    (hd : Q q z∣t*Nat.lcm (cofaceFree q z (z/r)) (cofaceFree q z (z/s))) :
    orbitNeeded q z t s∣residual (cofaceFree q z (z/r)) (cofaceFree q z (z/s)) ∧
    a (z-1)<orbitNeeded q z t s ∧
    a (z-1)^(i-2)*Nat.gcd (a (q*(z/s))) (a z)≤t*orbitNeeded q z t s := by
  have hx := Nat.zero_lt_of_lt h.pair.right.large
  have hu := coface_free_pos (z:=z) hx (tie_mass_div hr).1
  have hw' := coface_free_pos (z:=z) hx (tie_mass_div hv).1
  have hg := q_pos hx (by omega : 0<z)
  have hy := positive (show 0<z-1 by omega)
  have he : 1< i-2 := Nat.lt_of_not_ge fun hh'=>not_lt_of_ge (le_trans
    (by simpa using Nat.pow_le_pow_right hy hh') (Nat.le_mul_of_pos_left _ ht)) hl
  obtain ⟨h₁,h₂⟩ := orbit_final_part hg ht hd hu hw'
  have h₃ := Nat.pos_of_dvd_of_pos (residual_dvd (residual (Q q z) t)
    (cofaceFree q z (z/s))) (Nat.pos_of_dvd_of_pos (residual_dvd ..) hg)
  have h₄ := h.orbit_trim_one hz hs hf hh (by omega : 2≤ i)
    (by omega) (by omega) (by omega) hv (Nat.mul_pos ht h₃) h₂
  have h₅ := Nat.gcd_pos_of_pos_right (a (q*(z/s))) (positive (by omega : 0<z))
  exact ⟨h₁,Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hl
    (le_trans (Nat.le_mul_of_pos_right _ h₅) h₄)),h₄⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_final_needed
