import A211384Track22FiniteOrbitRange

/-!
# Uniform descent for seven prime factors away from the five and binary-drop cases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitSevenCut (b : Nat) :=
  max (max (2^40) (orbitLimit b))
    (2*binaryGridBox (a (2*(6^81+orbitLimit b^7))))

theorem Peak.orbit_seven_cut (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card=7) (hu : ¬5∣z)
    (hb : 2^109≤b) (hq : orbitSevenCut b≤q) :
    6*Q q (z-1)≤Q q z*a (z-1) := by
  by_contra! hg
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hq
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₀
  have h₄ : z≤6^81+orbitLimit b^7 := by
    by_cases hz' : 6^81≤z
    · exact le_trans (h.orbit_range_bound hz hs hf hh ho hl
        (h.orbit_exponent hz' hg h₂) hu hb h₃) (Nat.le_add_left _ _)
    exact le_trans (le_of_not_ge hz') (Nat.le_add_right _ _)
  have hc : packCeiling z≤a (2*(6^81+orbitLimit b^7)) := by
    unfold packCeiling
    exact le_trans (Nat.div_le_self _ _)
      (le_trans (Nat.sub_le _ _) (term_mono (Nat.mul_le_mul_left _ h₄)))
  exact not_lt_of_ge h₁ (h.binary_cap (by omega) (by omega) hs hf hc)

theorem Peak.orbit_seven_power_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card=7) (hu : ¬5∣z)
    (hq : orbitSevenCut (2^109)≤q) (hm : 0<m) (hp : spanGridFactor m*z≤q^m) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc fun hf=>not_lt_of_ge
    (h.orbit_seven_cut hz hs hf hh ho hl hu le_rfl hq)
    (h.span_grid_other_power hz hs hf hh hm hp)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_seven_cut
#print axioms A211384Rounding.Peak.orbit_seven_power_descent
