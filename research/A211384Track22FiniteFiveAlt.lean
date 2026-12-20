import A211384Track22FiniteFiveGeneral

/-!
# Alternative pairings for the smallest supports
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem five_even_low (hu : 11≤u) (hx : 0<x)
    (hd : 2*(3*(5*(7*(u*x))))≤420*y) :
    8*(2*(3*(5*(7*(u*x)))))*(spanFee 2 3 5 7 (u*x)*Q 2 (3*(5*(7*x))))≤
      a (231*y)*a (165*y)*a (105*y) := by
  have h₁ := even_pair_separate (by omega : 2*3≤7) (by omega : 2*(7*(5*(u*x)))≤165*y)
  have h₂ := even_pair_separate (by omega : 2*5≤u) (by rw [show u*(3*(7*x))=3*(7*(u*x)) by ac_rfl];omega : 2*(u*(3*(7*x)))≤105*y)
  have h₃ := five_even_pay (by omega : 3≤3) (by omega : 5≤5) (by omega : 7≤7)
    (by omega : 7≤u) hx
  have h₄ := term_mono (by omega : 3*(5*(7*(u*x)))≤231*y)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (spanFee 2 3 5 7 (u*x)*Q 2 (3*(5*(7*x)))) h₃)
    (by unfold spanFee;exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₄ h₁) h₂)))

theorem Prior.five_even_three (h : Prior n) (hx : 0<x)
    (hd : 2*(3*(7*(11*(13*x))))≤420*y) (hn : 420*y<n) :
    8*(2*(3*(7*(11*(13*x)))))*(spanFee 2 3 7 11 (13*x)*Q 2 (3*(7*(11*x))))≤
      a (231*y)*a (165*y)*a (105*y) := by
  have h₁ := even_pair_separate (by omega : 2*3≤7) (by omega : 2*(7*(11*(13*x)))≤165*y)
  have h₂ := h.five_pair_left (by decide : 5≤11) (by decide : 13≤13) (by decide) (by decide)
    (by omega : 6≤3*(7*x)) (by omega) hn
  have h₃ := five_even_pay (by omega : 3≤3) (by omega : 5≤11) (by omega : 7≤7)
    (by omega : 7≤13) hx
  have h₄ := term_mono (by omega : 3*(7*(11*(13*x)))≤231*y)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (spanFee 2 3 7 11 (13*x)*Q 2 (3*(7*(11*x)))) h₃)
    (by unfold spanFee;exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₄ h₁) h₂)))

theorem Prior.five_even_five (h : Prior n) (hx : 0<x)
    (hd : 2*(5*(7*(11*(13*x))))≤420*y) (hn : 420*y<n) :
    8*(2*(5*(7*(11*(13*x)))))*(spanFee 2 5 7 11 (13*x)*Q 2 (5*(7*(11*x))))≤
      a (231*y)*a (165*y)*a (105*y) := by
  have h₁ := h.five_pair_right (by decide : 11≤11) (by decide : 3≤7) (by decide)
    (by omega : 6≤5*(13*x)) (by omega) hn
  have h₂ := even_pair_separate (by omega : 2*5≤13) (by omega : 2*(13*(7*(11*x)))≤105*y)
  have h₃ := five_even_pay (by omega : 3≤7) (by omega : 5≤5) (by omega : 7≤11)
    (by omega : 7≤13) hx
  have h₄ := term_mono (by omega : 5*(7*(11*(13*x)))≤231*y)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul_right (spanFee 2 5 7 11 (13*x)*Q 2 (5*(7*(11*x)))) h₃)
    (by unfold spanFee;exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul (Nat.mul_le_mul h₄ h₁) h₂)))

end A211384Rounding
#print axioms A211384Rounding.five_even_low
#print axioms A211384Rounding.Prior.five_even_three
#print axioms A211384Rounding.Prior.five_even_five
