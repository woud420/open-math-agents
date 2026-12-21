import A211384Track22FiniteOrbitTrimOdd

/-!
# A uniform lower bound after removing one unrestricted factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_trim_one (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (hr : r∈z.primeFactors)
    (ht : 0<t) (hd : Q q z∣t*cofaceFree q z (z/r)) :
    a (z-1)^(i-2)*Nat.gcd (a (q*(z/r))) (a z)≤t := by
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hh' := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hh'
  have h₀ := h.orbit_mixed_after (by omega : 0< i) hp hq hw
    (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hr).2.1) (tie_mass_div hr).2
  have h₁ := Nat.le_of_dvd (Nat.mul_pos ht (coface_free_pos hq' (tie_mass_div hr).1)) hd
  rw [←face_trim_mul hq' (by omega) (Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hr).2.1)] at h₁
  have h₂ := Nat.le_of_mul_le_mul_right h₁ (coface_free_pos hq' (tie_mass_div hr).1)
  have h₃ := Nat.pow_le_pow_left hh'.le (i-1)
  rw [←Nat.pow_mul,show 2*(i-1)=i+(i-2) by omega,Nat.pow_add] at h₃
  have h₄ := Nat.mul_le_mul_right (a z) h₃
  rw [←Nat.pow_succ,show (i-1).succ=i by omega] at h₄
  have h₅ := le_trans (Nat.mul_le_mul_right _ h₄) h₀
  rw [Nat.mul_right_comm _ (a z)] at h₅
  have h₆ := Nat.le_of_mul_le_mul_right h₅ (positive (by omega))
  rw [Nat.mul_assoc] at h₆
  exact le_trans (Nat.le_of_mul_le_mul_left h₆ (Nat.pow_pos (positive (by omega)))) h₂

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_trim_one
