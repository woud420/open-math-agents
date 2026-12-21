import A211384Track22FiniteOrbitPrefixBand

/-!
# Descent from a single computed path or an empty reverse interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_half_descent (h : Peak 2 q z)
    (hz : 26≤z) (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) {f : Nat → Nat}
    (hp : ∀ d,1≤d → d<q*z → f d=a d)
    (hl : ¬OrbitHalfBand f q z ∨
      ¬ReturnGreedyPath f q z (orbitPrefixStart f q z)) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  have h₀ := h.pair.right.large
  have h₁ := Nat.le_mul_of_pos_left z (Nat.zero_lt_of_lt h₀)
  rcases hl with hl|hl
  · exact hl ((orbit_half_band_iff (by omega) hp
      (h.step_resets (by omega) (by omega) hs hf).2.2).mpr (h.orbit_half_target hz hs hf he hp))
  rw [orbit_prefix_start hz h₀ hp] at hl
  exact hl (h.return_greedy_path hz (by omega) hs hf he hp)

theorem Peak.orbit_half_empty (h : Peak 2 q z)
    (hz : 26≤z) (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) {f : Nat → Nat}
    (hp : ∀ d,1≤d → d<q*z → f d=a d)
    (hl : let D := orbitPrefixMod (orbitHalfExtend f (q*z))
          let t := orbitHalfTarget f q z
          orbitReverse D (q*z+1) (2*(q*z)) (t+1)≤orbitReverse D (q*z+1) (2*(q*z)) t) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.orbit_half_descent hz hc hs he hp
  left
  rintro ⟨ha,hb⟩
  exact Nat.not_lt_of_ge hl (Nat.lt_of_le_of_lt ha hb)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_half_descent
#print axioms A211384Rounding.Peak.orbit_half_empty
