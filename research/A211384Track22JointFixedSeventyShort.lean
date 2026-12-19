import A211384Track22JointFixedSeventyWide

/-!
# Cubic transfer at all shorter separations for 71
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_seventy_first (h : Prior n) (hy : 10000≤y)
    (hz : 6*y≤z) (hu : z≤9*y) (hn : 2*(71*y)<n)
    (hc : Q 2 y≤b) (hf : Q 2 (71*y)≤b) (hh : Q 2 z≤b) :
    a ((71*y+1)/2)*a z≤b^3*(a (71*y)*a y) := by
  let u := (z+4)/5
  let v := max ((71*y+5)/6) ((25*u+2)/3)
  have hu' : z≤5*u ∧ 5*u≤z+4 := by unfold u;omega
  have hv : (71*y+1)/2≤3*v ∧ 25*u≤3*v ∧ v≤2*z ∧ 9*v≤2*(71*y) := by
    unfold v;omega
  have ha := Nat.mul_le_mul_right (a y) hc
  have hb := Nat.mul_le_mul_right (a (71*y)) hf
  have he := Nat.mul_le_mul_right (a z) hh
  rw [quot] at ha hb he
  have h₃ := h.product (by decide : 0<5) (by decide : 0<5)
    (by omega : 1<u) (.inl (by decide)) (by omega)
  have h₄ := h.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<v) (.inr (by decide)) (by omega)
  have h₅ : a z*a z≤a (3*v)*(b*a y) :=
    Nat.le_trans (Nat.mul_le_mul (term_mono hu'.1) (term_mono hu'.1))
      (Nat.le_trans h₃ (Nat.mul_le_mul (term_mono (by omega))
        (Nat.le_trans (term_mono (by omega)) ha)))
  have h₆ : a ((71*y+1)/2)*a (3*v)≤b*a (71*y)*(b*a z) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (term_mono hv.1)) (Nat.le_trans h₄
      (Nat.mul_le_mul (Nat.le_trans (term_mono (by omega)) hb)
        (Nat.le_trans (term_mono hv.2.2.1) he)))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [Nat.mul_assoc _ (a z),Nat.pow_succ b 2,Nat.pow_two]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₅)
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h₆) (Nat.le_of_eq (by ac_rfl))

theorem Prior.fixed_seventy_second (h : Prior n) (hy : 10000≤y)
    (hz : 9*y≤z) (hu : z≤12*y) (hn : 2*(71*y)<n)
    (hc : Q 2 y≤b) (hf : Q 2 (71*y)≤b) (hh : Q 2 z≤b) :
    a (24*y)*a z≤b^3*(a (71*y)*a y) := by
  have ha := Nat.mul_le_mul_right (a y) hc
  have hb := Nat.mul_le_mul_right (a (71*y)) hf
  have he := Nat.mul_le_mul_right (a z) hh
  rw [quot] at ha hb he
  have h₁ := h.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<2*y) (.inl (by decide)) (by omega)
  have h₂ := h.product (by decide : 0<2) (by decide : 0<5)
    (by omega : 1<6*y) (.inr (by decide)) (by omega)
  have h₃ := h.product (by decide : 0<2) (by decide : 0<11)
    (by omega : 1<6*y) (.inr (by decide)) (by omega)
  have h₄ : a (6*y)*a (6*y)≤b*a z*(b*a y) := by
    apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 6*y≤3*(2*y)))
      (term_mono (by omega : 6*y≤3*(2*y))))
    exact Nat.le_trans h₁ (Nat.mul_le_mul (Nat.le_trans (term_mono (by omega)) he) ha)
  have h₅ : a z*a (24*y)≤a (11*(6*y))*a (6*y) := by
    apply Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : z≤2*(6*y)))
      (term_mono (by omega : 24*y≤5*(6*y))))
    exact Nat.le_trans h₂ (Nat.mul_le_mul_right _ (term_mono (by omega)))
  have h₆ : a z*a (11*(6*y))≤b*a (71*y)*a (6*y) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (term_mono (by omega : z≤2*(6*y))))
    exact Nat.le_trans h₃ (Nat.mul_le_mul_right _ (Nat.le_trans (term_mono (by omega)) hb))
  apply Nat.le_of_mul_le_mul_left _ (positive (by omega : 0<z))
  rw [Nat.mul_comm (a (24*y))]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₅)
  rw [←Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₆)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₄)
  rw [Nat.pow_succ b 2,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.fixed_seventy_short (h : Prior n)
    (hy : 10000≤y) (hz : 6*y≤z) (hu : 2*z≤71*y) (hn : 2*(71*z)<n)
    (hc : Q 2 y≤b) (hf : Q 2 (71*y)≤b) (hh : Q 2 z≤b) (hg : Q 2 (71*z)≤b) :
    Q 71 y^3≤b^10*Q 71 z^2 := by
  let d := (71*y+4)/5
  have hd : 71*y≤5*d ∧ 5*d≤71*y+4 := by unfold d;omega
  by_cases h₁ : 71*y≤6*z
  · exact h.fixed_seventy_middle hy h₁ hu hn hc hf hh hg
  by_cases h₂ : z≤9*y
  · apply h.fixed_seventy_cube hy (by omega) (by omega) hn (by omega) hc hf hg hd
      (by decide : 0<2) (by decide : 0<11) (.inr (by decide))
      (by omega : 1<(71*y+1)/2) (by omega) (by omega) (by omega)
    exact h.fixed_seventy_first hy hz h₂ (by omega) hc hf hh
  apply h.fixed_seventy_cube hy (by omega) (by omega) hn (by omega) hc hf hg hd
    (by decide : 0<3) (by decide : 0<16) (.inl (by decide))
    (by omega : 1<24*y) (by omega) (by omega) (by omega)
  exact h.fixed_seventy_second hy (by omega) (by omega) (by omega) hc hf hh

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_seventy_short
