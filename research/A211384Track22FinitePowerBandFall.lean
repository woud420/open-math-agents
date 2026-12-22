import A211384Track22FinitePowerSquareSpread

/-!
# Simultaneous tests at the right endpoint of a short interval

If L and R are multiples of m and the increase is at most a(L/m),
then Q_m cannot rise from L/m through R/m. A factor of the last
quotient missing from the total increase forces a strict decrease.
-/

namespace A211384Rounding.PowerLoss

variable {m x z i j q U L R : ℕ}

theorem band_antitone (hw : a (m*z) ≤ a (m*x) + a x)
    (hi : x ≤ i) (hij : i < j) (hj : j ≤ z) :
    Q m j ≤ Q m i := by
  have h₁ := term_mono (Nat.mul_le_mul_left m hi)
  have h₂ := term_mono (Nat.mul_le_mul_left m hj)
  have h₃ := term_mono hi
  have h₄ := strict_index hij
  by_contra! h
  have h₅ := Nat.mul_le_mul_right (a j) (show Q m i+1 ≤ Q m j from h)
  rw [Nat.add_mul,Nat.one_mul,quot] at h₅
  have h₆ := Nat.mul_le_mul_left (Q m i) h₄.le
  rw [quot] at h₆
  omega

theorem band_strict (hx : x < z)
    (hw : a (m*z) ≤ a (m*x)+a x) (hu : U ∣ Q m z)
    (hf : ¬ U ∣ a (m*z)-a (m*x)) : Q m z < Q m x := by
  refine lt_of_le_of_ne (band_antitone hw le_rfl hx le_rfl) ?_
  intro he
  apply hf
  rw [← quot,← quot m x,← he]
  exact Nat.dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hu _)

theorem final_quotient_dvd (hz : 0 < z) (hp : 0 < q) (hq : q ∣ m) :
    Q q (m*z/q) ∣ Q m z := by
  obtain ⟨b,rfl⟩ := hq
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ hp]
  apply Nat.dvd_of_mul_dvd_mul_right (positive hz)
  refine ⟨Q b z,?_⟩
  rw [quot,Nat.mul_assoc,Nat.mul_right_comm _ (a z),Nat.mul_assoc,quot,quot]

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.band_strict
#print axioms A211384Rounding.PowerLoss.final_quotient_dvd
