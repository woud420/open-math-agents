import A211384Track22OrbitTightCross

/-!
# Every divisor of the scale gives a factorization on both sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_tight_product (hb : 0 < b) (y j : Nat) :
    Q y (j*b)*Q j b = Q (y*j) b := by
  apply Nat.eq_of_mul_eq_mul_right (positive hb)
  rw [Nat.mul_assoc, quot, quot, quot, Nat.mul_assoc]

theorem OrbitTight.inner (h : OrbitTight p) (c : OrbitCross p (i*j) q)
    (hi : 0 < i) (hj : 0 < j) :
    Q j (q-1) ≤ Q j q ∧ Q i (j*q) ≤ Q i (j*(q-1)) ∧
    Q i (j*(q-1))*Q j (q-1) = Q i (j*q)*Q j q := by
  have hp := h.large
  have hq := c.large
  have hl := c.start
  have hr := c.stop
  rw [Nat.mul_assoc] at hl hr
  have hm := Nat.mul_le_mul_left j (show q-1 ≤ q by omega)
  have ho := h.order (Nat.le_trans (by omega : p ≤ q-1)
    (Nat.le_mul_of_pos_left _ hj)) hm hl hr
  have ht : Q i (j*(q-1))*Q j (q-1) = Q i (j*q)*Q j q := by
    rw [orbit_tight_product (by omega), orbit_tight_product (by omega), h.rigid c]
  refine ⟨?_, ho, ht⟩
  have hv := Nat.mul_le_mul_right (Q j (q-1)) ho
  rw [ht] at hv
  exact Nat.le_of_mul_le_mul_left hv (q_pos hi (Nat.mul_pos hj (by omega)))

theorem OrbitTight.factor_dvd (h : OrbitTight p) (c : OrbitCross p (i*j) q) :
    Q j (q-1) ∣ Q (i*j) q ∧ Q j q ∣ Q (i*j) q := by
  have hp := h.large
  have hq := c.large
  constructor
  · rw [← h.rigid c, ← orbit_tight_product (by omega)]
    exact Nat.dvd_mul_left ..
  · rw [← orbit_tight_product (by omega)]
    exact Nat.dvd_mul_left ..

end A211384Rounding
#print axioms A211384Rounding.OrbitTight.inner
#print axioms A211384Rounding.OrbitTight.factor_dvd
