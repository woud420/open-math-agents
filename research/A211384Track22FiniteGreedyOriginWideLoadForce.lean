import A211384Track22FiniteGreedyOriginWideLoadBound

/-!
# Eliminating dependence on the number of forbidden endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_load_cancel (_hx : 0<x) (hy : 36≤y) (hn : y^3<36*x)
    (hc : 4*c^3≤y) (hm : x^43<4*(x*y^12*c)^3*y^43) :
    False := by
  have h₁ : y^2≤x := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<y)
    rw [←Nat.pow_succ]
    exact le_trans hn.le (le_trans (Nat.mul_le_mul_right _ hy) (le_of_eq (Nat.mul_comm ..)))
  have h₂ : y^80≤x^40 := by
    rw [show 80=2*40 by decide,Nat.pow_mul]
    exact Nat.pow_le_pow_left h₁ _
  have h₃ : 4*(x*y^12*c)^3*y^43≤x^43 := by
    rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,show 43=40+3 by decide]
    apply le_trans (le_of_eq (by ring : _ = 4*c^3*(x^3*y^79)))
    apply le_trans (Nat.mul_le_mul_right _ hc)
    rw [Nat.mul_left_comm,←Nat.pow_succ',Nat.pow_add,Nat.mul_comm (x^40)]
    exact Nat.mul_le_mul_left _ h₂
  exact Nat.not_le_of_gt hm h₃


variable {L T : Finset Nat}

theorem OriginRowFrame.heavy (o : OriginRowFrame p z u 14 L) (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hr : r∈L) (hv : s∈L) (ht : t∈L) (hrs : r≠s) (hrt : r≠t) (hst : s≠t)
    (h₁ : originLoad z T r<a (z-1)^6) (h₂ : originLoad z T s<a (z-1)^6) (h₃ : originLoad z T t<a (z-1)^6)
    (hc : 4*(Nat.lcmUpto b^((p*p*z).log2+1))^3≤a (z-1)) :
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
  have hl := origin_row_cost_mul (origin_load_bound hz h₄ h₇ h₅.le h₈.le h₁ h₂ ha.1)
    (origin_load_bound hz h₄ h₁₀ h₅.le h₁₁.le h₁ h₃ ha.2.1)
    (origin_load_bound hz h₇ h₁₀ h₈.le h₁₁.le h₂ h₃ ha.2.2) (o.fit h hz hr hv ht hrs hrt hst)
  have hm := origin_row_three (A211384Rounding.positive (by positivity : 0<p*z)) (A211384Rounding.positive (by omega : 0<z-1))
    (Nat.mul_pos (Nat.mul_pos (A211384Rounding.positive (by omega : 0<z))
      (Nat.pow_pos (A211384Rounding.positive (by omega : 0<z-1)))) (Nat.pow_pos (Nat.lcmUpto_pos b)))
    (h.origin_bridge_modulus hh) (Nat.le_of_dvd (Nat.mul_pos (modulus_pos _) hg) he)
    (o.gain r hr) (o.gain s hv) (o.gain t ht) hl
  have hn := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hn
  have hx := A211384Rounding.positive (by omega : 0<z)
  have hy : 36≤a (z-1) := by have := step_base_size (by omega : 26≤z);omega
  exact origin_load_cancel hx hy hn hc hm

end A211384Rounding
#print axioms A211384Rounding.origin_load_cancel
#print axioms A211384Rounding.OriginRowFrame.heavy
