import A211384Track22FinitePowerCubeEnd

/-!
# Distinct divisors below a scaled prime

For a fixed positive x the map d ↦ Q_d(x) preserves strict
order and divisibility.
-/

namespace A211384Rounding.PowerLoss

variable {p x d y i j c k r : ℕ}

theorem quotient_strict (hx : 0 < x) (h : i < j) : Q i x < Q j x := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a x)
  rw [quot,quot]
  exact strict_index (Nat.mul_lt_mul_of_pos_right h hx)

theorem quotient_dvd (hx : 0 < x) (h : i ∣ j) : Q i x ∣ Q j x := by
  apply Nat.dvd_of_mul_dvd_mul_right (positive hx)
  rw [quot,quot]
  exact divides (Nat.mul_dvd_mul h (Nat.dvd_refl x))

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.quotient_strict
