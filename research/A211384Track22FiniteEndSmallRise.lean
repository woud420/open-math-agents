import A211384Track22FiniteEndSmallCost

/-!
# Restricting the steep growth to a short interval below each base
-/
namespace A211384Rounding

variable {x n : Nat}

theorem small_thirty_rise (hx : 0<x) (hc : ThreePrimesOnly 2 3 5 x)
    (hm : a (2*(30*x))=modulus (2*(30*x)))
    (hu : a (30*x-1)<2*Q 2 (30*x)) :
    a (6*x)*a (10*x)<2*a (12*x) := by
  have ha := small_thirty_cost hx hc hm
  have hd := Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_le_of_lt (term_mono (by omega : 20*x≤30*x-1)) hu)
    (Nat.mul_pos (positive (by omega : 0<6*x)) (positive (by omega : 0<10*x)))
  rw [Nat.mul_assoc,←Nat.mul_assoc (Q ..)] at hd
  have he := Nat.lt_of_lt_of_le hd (Nat.mul_le_mul_left _ ha)
  rw [←Nat.mul_assoc 2, Nat.mul_comm (a (20*x))] at he
  exact Nat.lt_of_mul_lt_mul_right he

theorem Prior.small_105_rise (h : Prior n) (hx : 0<x) (hn : 105*x<n)
    (hc : ThreePrimesOnly 3 5 7 x) (hh : 2*a (105*x-1)<a (105*x))
    (hm : a (2*(105*x))=modulus (2*(105*x)))
    (hu : a (105*x-1)<2*Q 2 (105*x)) :
    a (10*x)*a (14*x)<a (15*x) := by
  have ha := small_105_cost hx hc (reset_large (by omega) hh) hm
  have hb := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<15*x) (.inr (by decide)) (by omega)
  rw [show 2*(15*x)=30*x by omega] at hb
  have hc' := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : 42*x≤3*(15*x)))) hb
  have hd := Nat.le_trans ha (Nat.mul_le_mul_right _ hc')
  have he := Nat.lt_of_le_of_lt (term_mono (by omega : 2*(3*(15*x))≤105*x-1)) hu
  have hf := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (term_mono
    (by omega : 70*x≤105*x-1))) hh
  have hi := Nat.mul_lt_mul_of_lt_of_le he (Nat.le_of_lt hf)
    (by have := positive (by omega : 0<70*x);omega)
  rw [Nat.mul_left_comm,Nat.mul_assoc 2 (Q ..)] at hi
  have hk := Nat.lt_of_mul_lt_mul_left hi
  have hl := Nat.mul_lt_mul_of_pos_right hk (positive (by omega : 0<15*x))
  rw [Nat.mul_right_comm _ (a (15*x))] at hd
  rw [Nat.mul_assoc (Q .. * a (105*x))] at hd
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hd hl)

end A211384Rounding
#print axioms A211384Rounding.small_thirty_rise
#print axioms A211384Rounding.Prior.small_105_rise
