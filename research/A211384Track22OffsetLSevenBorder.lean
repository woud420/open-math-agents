import A211384Track22OffsetLSevenCube

/-!
# A cubic bound at the third of the upper index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_seven_border (h : Prior n) (hp : 61≤p) (hp' : p≤67)
    (hy : 10000≤y) (hn : 2*(p*y)<n) (hc : Q 2 y≤b) (hf : Q 2 (p*y)≤b) :
    a ((p*y+2)/3)^3≤b^3*(a (p*y)^2*a y) := by
  let d := (p*y+2)/3
  let u := (d+2)/3
  have hd : p*y≤3*d ∧ 3*d≤p*y+2 := by unfold d;omega
  have hu : d≤3*u ∧ 3*u≤d+2 := by unfold u;omega
  have h₁ := Nat.mul_le_mul_right y hp
  have h₂ := Nat.mul_le_mul_right y hp'
  have ha := Nat.mul_le_mul_right (a y) hc
  have hb := Nat.mul_le_mul_right (a (p*y)) hf
  rw [quot] at ha hb
  have h₃ := h.product (by decide : 0<3) (by decide : 0<3)
    (by omega : 1<u) (.inl (by decide)) (by omega)
  have h₄ := h.product (by decide : 0<4) (by decide : 0<13)
    (by omega : 1<2*y) (.inr (by decide)) (by omega)
  have h₅ : a d*a d≤b*a (p*y)*a u :=
    Nat.le_trans (Nat.mul_le_mul (term_mono hu.1) (term_mono hu.1))
      (Nat.le_trans h₃ (Nat.mul_le_mul_right _ (Nat.le_trans (term_mono (by omega)) hb)))
  have h₆ : a u*a d≤b*a (p*y)*(b*a y) :=
    Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : u≤4*(2*y)))
      (term_mono (by omega : d≤13*(2*y)))) (Nat.le_trans h₄
        (Nat.mul_le_mul (Nat.le_trans (term_mono (by omega)) hb) ha))
  rw [Nat.pow_succ _ 2,Nat.pow_two]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₅)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₆)
  rw [Nat.pow_succ b 2,Nat.pow_two,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

end A211384Rounding
#print axioms A211384Rounding.Prior.off_seven_border
