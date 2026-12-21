import A211384Track22FiniteOrbitSix
import A211384Track22FiniteSquareBinaryPeak

/-!
# A single threshold for the opposite prime in the six-prime case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitCut (b : Nat) :=
  max (orbitLimit b) (2*binaryGridBox (a (2*orbitLimit b^6)))

theorem Peak.orbit_uniform (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card≤6) (hb : 63504≤b) :
    q<orbitCut b := by
  apply Nat.lt_of_not_ge
  intro he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp he
  have h₃ := h.orbit_six hz hs hf hh ho hl hb h₁
  have hc : packCeiling z≤a (2*orbitLimit b^6) := by
    unfold packCeiling
    exact le_trans (Nat.div_le_self _ _)
      (le_trans (Nat.sub_le _ _) (term_mono (Nat.mul_le_mul_left _ h₃)))
  exact not_lt_of_ge h₂ (h.binary_cap (by omega) (by omega) hs hf hc)

theorem Peak.orbit_uniform_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card≤6) (hq : orbitCut 63504≤q) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc fun hf=>not_lt_of_ge hq (h.orbit_uniform hz hs hf hh ho hl le_rfl)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_uniform
#print axioms A211384Rounding.Peak.orbit_uniform_descent
