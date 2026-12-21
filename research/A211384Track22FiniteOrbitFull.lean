import A211384Track22FiniteOrbitOther
import A211384Track22FiniteJointLossOrbitFullLeast

/-!
# All seven-prime supports at sufficiently large opposite prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_full_bound (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card=7)
    (hb : 2*255^6≤b) (hq : orbitLimit b≤q) (ht : spanGridThreshold 7 3≤q)
    (hz' : 6^81≤z) (hq' : 2^40≤q) :
    z≤orbitLimit b^7 := by
  have h₀ : (orbitAbove z 3).card≤7 :=
    le_trans (Finset.card_le_card (Finset.filter_subset ..)) hl.le
  have hg := h.orbit_above_other hz hs hf hh (by decide : 3≤3) h₀ ht
  have hy := h.orbit_exponent hz' hg hq'
  obtain ⟨p,hp,hp'⟩ := h.joint_full_least hz hs hf hh ho hl
  have hr := h.joint_full_upper hz hs hf hh ho hl hy hp hp'.le
  have h₁ := h.joint_full_five hz hs hf hh ho hl hy
  have h₂ := positive (Nat.sqrt_pos.mpr (by omega : 1≤z))
  have h₃ := le_trans (Nat.le_mul_of_pos_left _ h₂) h₁.le
  have h₄ := h.orbit_bound hz hs hf hh ho h₃ (fun r hh'=>le_trans (hr r hh') hb) hq
  rwa [hl] at h₄

theorem Peak.orbit_full_cut (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card=7)
    (hb : 2*255^6≤b) (ht : spanGridThreshold 7 3≤q) :
    q<orbitSevenCut b := by
  apply Nat.lt_of_not_ge
  intro hq
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hq
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₀
  have h₄ : z≤6^81+orbitLimit b^7 := by
    by_cases hz' : 6^81≤z
    · exact le_trans (h.orbit_full_bound hz hs hf hh ho hl hb h₃ ht hz' h₂)
        (Nat.le_add_left _ _)
    exact le_trans (le_of_not_ge hz') (Nat.le_add_right _ _)
  have hc : packCeiling z≤a (2*(6^81+orbitLimit b^7)) := by
    unfold packCeiling
    exact le_trans (Nat.div_le_self _ _)
      (le_trans (Nat.sub_le _ _) (term_mono (Nat.mul_le_mul_left _ h₄)))
  exact not_lt_of_ge h₁ (h.binary_cap (by omega) (by omega) hs hf hc)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_full_bound
#print axioms A211384Rounding.Peak.orbit_full_cut
