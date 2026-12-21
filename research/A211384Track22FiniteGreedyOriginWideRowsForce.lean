import A211384Track22FiniteGreedyOriginWideRowsFrame

/-!
# A large common factor between earlier greedy multipliers in every surviving triple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L T : Finset Nat}

theorem OriginRowFrame.force (o : OriginRowFrame p z u i L) (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hr : r∈L) (hv : s∈L) (ht : t∈L) (hrs : r≠s) (hrt : r≠t) (hst : s≠t)
    (h₁ : OriginRowClear z T r) (h₂ : OriginRowClear z T s) (h₃ : OriginRowClear z T t)
    (hc : 4*originRowCost (p*p*z) z b T^3≤a (z-1)^(3*i+1)) :
    OriginRowApart b T r s ∨ OriginRowApart b T r t ∨ OriginRowApart b T s t := by
  by_contra! ha
  have hp := h.pair.left.large
  obtain ⟨h₄,h₅,h₆⟩ := o.row r hr
  obtain ⟨h₇,h₈,h₉⟩ := o.row s hv
  obtain ⟨h₁₀,h₁₁,h₁₂⟩ := o.row t ht
  have hd := (part_spec (p*p*z) (p*p*z) (modulus (p*p*z))).mp (Nat.dvd_refl _)
  have he := origin_wide_gcd (A211384Rounding.positive h₄) (A211384Rounding.positive h₇) (A211384Rounding.positive h₁₀) (modulus_pos _)
    (hd _ h₄ h₅ h₆) (hd _ h₇ h₈ h₉) (hd _ h₁₀ h₁₁ h₁₂)
  have hg := Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left (a s) (A211384Rounding.positive h₄))
    (Nat.gcd_pos_of_pos_left (a t) (A211384Rounding.positive h₄))) (Nat.gcd_pos_of_pos_left (a t) (A211384Rounding.positive h₇))
  have hl := origin_row_cost_mul (origin_row_clear_bound h₄ h₇ h₅.le h₈.le h₁ h₂ ha.1)
    (origin_row_clear_bound h₄ h₁₀ h₅.le h₁₁.le h₁ h₃ ha.2.1)
    (origin_row_clear_bound h₇ h₁₀ h₈.le h₁₁.le h₂ h₃ ha.2.2) (o.fit h hz hr hv ht hrs hrt hst)
  have hm := origin_row_three (A211384Rounding.positive (by positivity : 0<p*z)) (A211384Rounding.positive (by omega : 0<z-1))
    (Nat.mul_pos (origin_row_trim_pos z T) (Nat.pow_pos (Nat.lcmUpto_pos b)))
    (h.origin_bridge_modulus hh) (Nat.le_of_dvd (Nat.mul_pos (modulus_pos _) hg) he)
    (o.gain r hr) (o.gain s hv) (o.gain t ht) hl
  have hn := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hn
  exact Nat.not_le_of_gt (origin_bridge_scale
    (by have := step_base_size (by omega : 26≤z);omega) hn hm) hc

end A211384Rounding
#print axioms A211384Rounding.OriginRowFrame.force
