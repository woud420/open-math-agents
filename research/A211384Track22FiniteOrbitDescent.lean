import A211384Track22FiniteOrbitFull

/-!
# Descent at any large opposite prime for odd supports of size at most seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitBound := max (orbitCut 63504)
    (max (spanGridThreshold 7 3) (orbitSevenCut (2*255^6)))

theorem Peak.orbit_at_most_seven (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card≤7) : q<orbitBound := by
  apply Nat.lt_of_not_ge
  intro hq
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hq
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  by_cases he : z.primeFactors.card≤6
  · exact not_lt_of_ge h₁ (h.orbit_uniform hz hs hf hh ho he le_rfl)
  exact not_lt_of_ge h₄ (h.orbit_full_cut hz hs hf hh ho (by omega) le_rfl h₃)

theorem Peak.orbit_descent (h : Peak 2 q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card≤7) (hq : orbitBound≤q) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) :=
  h.test_descent (by omega) hc fun hf=>not_lt_of_ge hq (h.orbit_at_most_seven hz hs hf hh ho hl)

theorem orbit_descent :
    ∃ m, ∀ q z, m≤q → ¬2∣z → z.primeFactors.card≤7 →
      Peak 2 q z → 27≤z → ¬Nat.Prime z → (test 2 q z).oneSided (a (z-1)+2) →
      a (z-1)<2*(slots 2 q z+1) → Earlier (2*q*z) :=
  ⟨orbitBound,fun _ _ hq ho hl h hz hc hs hh=>(h.orbit_descent hz hc hs hh ho hl hq).2⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_at_most_seven
#print axioms A211384Rounding.Peak.orbit_descent
#print axioms A211384Rounding.orbit_descent
