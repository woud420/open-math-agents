import A211384Track22FiniteOrbitBound

/-!
# Uniform descent at large odd binary peaks with at most six primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option exponentiation.threshold 10000 in
theorem Peak.orbit_six (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card≤6) (hb : 63504≤b)
    (hq : orbitLimit b≤q) : z≤orbitLimit b^6 := by
  have h₁ := h.joint_orbit_power hz hs hf hh ho hl
  have h₂ := positive (Nat.sqrt_pos.mpr (by omega : 1≤z))
  have h₃ := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.pow_pos h₂)) h₁
  have h₄ : Q 2 z^3≤a (z-1)^5 := by
    apply Nat.le_of_not_lt
    intro he
    have h₅ := Nat.pow_lt_pow_left he (by decide : (2:Nat)≠0)
    have h₆ := Nat.pow_lt_pow_left h₃ (by decide : (3:Nat)≠0)
    rw [←Nat.pow_mul,←Nat.pow_mul] at h₅ h₆
    exact not_lt_of_ge (Nat.pow_le_pow_right (positive (by omega : 0<z-1))
      (by decide : 3*3≤5*2)) (lt_trans h₅ h₆)
  have ht := h.joint_orbit_finite hz hs hf hh ho hl
  have hpos : 0<orbitLimit b := Nat.pow_pos (Nat.pow_pos (by omega : 0<b))
  exact le_trans (h.orbit_bound hz hs hf hh ho h₄ (fun _ hr=>le_trans (ht.small hr).le hb) hq)
    (Nat.pow_le_pow_right hpos hl)

theorem Peak.orbit_six_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card≤6) (hq : orbitLimit 63504≤q)
    (hu : orbitLimit 63504^6<z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc fun hf=>not_le_of_gt hu (h.orbit_six hz hs hf hh ho hl le_rfl hq)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_six
#print axioms A211384Rounding.Peak.orbit_six_descent
