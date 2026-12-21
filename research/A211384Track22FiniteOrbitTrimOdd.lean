import A211384Track22FiniteOrbitTrimHigh
import A211384Track22FiniteReturnBound

/-!
# Odd covering coefficients independent of the relative sizes of q and z
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_trim_single (hq : 0<q) (hz : 0<z) (hr : r∈z.primeFactors)
    (he : q≤r) : cofaceFree q z (z/r)≤a (z-1) := by
  have h₁ : 0<z/r := (tie_mass_div hr).1
  have h₂ := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1
  have h₃ := Nat.le_of_dvd (positive (Nat.mul_pos hq h₁))
    (residual_dvd (a (q*(z/r))) (a z))
  rcases he.eq_or_lt with rfl|hl
  · rw [cofaceFree,h₂,residual,Nat.gcd_self,Nat.div_self (positive hz)]
    have := (tie_mass_div hr).2
    exact positive (by omega)
  have ht := Nat.mul_lt_mul_of_pos_right hl h₁
  exact le_trans h₃ (term_mono (by omega))

theorem orbit_trim_odd (hz : 3≤z) (hr : r∈z.primeFactors) (q : Nat) :
    0<2*(q/r)+1 ∧ ¬2∣2*(q/r)+1 ∧
    a (q*(z/r))≤a ((2*(q/r)+1)*(z-1)) := by
  have hu := (tie_mass_div hr).1
  have hv := (Nat.mem_primeFactors.mp hr).1.one_lt
  have he := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1
  refine ⟨by omega,by omega,term_mono ?_⟩
  by_cases hh : q<r
  · have ht := Nat.mul_lt_mul_of_pos_right hh hu
    rw [Nat.div_eq_of_lt hh]
    omega
  have hh' : 1≤q/r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have ht := (Nat.div_lt_iff_lt_mul (by omega : 0<r)).mp (show q/r<q/r+1 by omega)
  have h₁ := Nat.mul_lt_mul_of_pos_right ht hu
  rw [Nat.mul_assoc,he] at h₁
  have h₂ := Nat.mul_le_mul_left (q/r) hz
  rw [Nat.mul_sub,Nat.mul_one]
  apply Nat.le_sub_of_add_le
  nlinarith only [h₁,h₂,hh']

end A211384Rounding
#print axioms A211384Rounding.orbit_trim_single
#print axioms A211384Rounding.orbit_trim_odd
