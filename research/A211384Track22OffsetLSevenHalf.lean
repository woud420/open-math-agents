import A211384Track22OffsetLSixEight

/-!
# An auxiliary product estimate at the lower endpoint of a short gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_seven_half (h : Prior n) (hp : 61≤p) (hp' : p≤67)
    (hy : 10000≤y) (hz : 6*y≤z) (hu : 6*z≤p*y) (hw : z≤10*y) (hn : 2*(p*y)<n)
    (hc : Q 2 y≤b) (hf : Q 2 (p*y)≤b) (hh : Q 2 z≤b) :
    a ((p*y+1)/2)*a z≤b^3*(a (p*y)*a y) := by
  let u := (z+4)/5
  let v := max ((p*y+5)/6) ((25*u+2)/3)
  have hu' : z≤5*u ∧ 5*u≤z+4 := by unfold u;omega
  have h₁ := Nat.mul_le_mul_right y hp
  have h₂ := Nat.mul_le_mul_right y hp'
  by_cases hz' : 8*z≤p*y
  · have hv : (p*y+1)/2≤3*v ∧ 25*u≤3*v ∧ v≤2*z ∧ 9*v≤2*(p*y) := by
      unfold v;omega
    have ha := Nat.mul_le_mul_right (a y) hc
    have hb := Nat.mul_le_mul_right (a (p*y)) hf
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
    have h₆ : a ((p*y+1)/2)*a (3*v)≤b*a (p*y)*(b*a z) :=
      Nat.le_trans (Nat.mul_le_mul_right _ (term_mono hv.1)) (Nat.le_trans h₄
        (Nat.mul_le_mul (Nat.le_trans (term_mono (by omega)) hb)
          (Nat.le_trans (term_mono hv.2.2.1) he)))
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
    rw [Nat.mul_assoc _ (a z),Nat.pow_succ b 2,Nat.pow_two]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h₅)
    rw [←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ h₆) (Nat.le_of_eq (by ac_rfl))
  let v := max ((p*y+3)/4) ((25*u+2)/3)
  have hv : (p*y+1)/2≤2*v ∧ 25*u≤3*v ∧ v≤2*z ∧ 6*v≤2*(p*y) := by
    unfold v;omega
  have ha := Nat.mul_le_mul_right (a y) hc
  have hb := Nat.mul_le_mul_right (a (p*y)) hf
  have he := Nat.mul_le_mul_right (a z) hh
  rw [quot] at ha hb he
  have h₃ := h.product (by decide : 0<5) (by decide : 0<5)
    (by omega : 1<u) (.inl (by decide)) (by omega)
  have h₄ := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<v) (.inr (by decide)) (by omega)
  have h₅ : a z*a z≤a (3*v)*(b*a y) :=
    Nat.le_trans (Nat.mul_le_mul (term_mono hu'.1) (term_mono hu'.1))
      (Nat.le_trans h₃ (Nat.mul_le_mul (term_mono (by omega))
        (Nat.le_trans (term_mono (by omega)) ha)))
  have h₆ : a ((p*y+1)/2)*a (3*v)≤b*a (p*y)*(b*a z) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (term_mono hv.1)) (Nat.le_trans h₄
      (Nat.mul_le_mul (Nat.le_trans (term_mono (by omega)) hb)
        (Nat.le_trans (term_mono hv.2.2.1) he)))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [Nat.mul_assoc _ (a z),Nat.pow_succ b 2,Nat.pow_two]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₅)
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ h₆) (Nat.le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.Prior.off_seven_half
