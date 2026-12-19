import A211384Track22FiniteRatioSpan

/-!
# Opposing bounds from two occurrences of the smallest support
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ratio_top (hx : 0<x) (hc : OddSupport 3 5 7 x)
    (hd : 210*x≤2*u)
    (hu : a u*a v<b*modulus (210*x)) :
    a v<b*(Q 2 (35*x)*Q 2 (21*x)*Q 2 (15*x)) := by
  have hh := span_fee (by decide : 1<3) (by decide : 1<5) (by decide : 1<7) hx hc
  rw [show 3*(5*(7*x))=105*x by omega, show 5*(7*x)=35*x by omega,
    show 3*(7*x)=21*x by omega, show 3*(5*x)=15*x by omega] at hh
  have hv : a v<b*(Q 2 (35*x)*Q 2 (21*x)*Q 2 (15*x)) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a (105*x))
    rw [show 210*x=2*(105*x) by omega,←pitch (by decide) (by omega)] at hu
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (term_mono (by omega : 105*x≤u)))
      (Nat.lt_of_lt_of_le hu ?_)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh))
      (Nat.le_of_eq (by ac_rfl))
  exact hv

theorem Prior.ratio_middle (h : Prior n) (hx : 0<x) (hc : OddSupport 3 5 7 x)
    (hd : 210*x≤2*u) (he : 5*(210*x)≤6*v) (hn : v<n)
    (hu : a u*a v<b*modulus (210*x)) :
    a (21*x)*a (15*x)<b*a (30*x) := by
  have hv := ratio_top hx hc hd hu
  have ha := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<24*x) (.inr (by decide)) (by omega)
  have hb := Nat.le_trans (Nat.mul_le_mul
    (term_mono (by omega : 2*(21*x)≤2*(24*x))) (term_mono (by omega : 2*(35*x)≤3*(24*x))))
    (Nat.le_trans ha (Nat.mul_le_mul (term_mono (by omega : 2*(3*(24*x))≤v))
      (term_mono (by omega : 24*x≤35*x))))
  rw [←quot 2 (35*x),←quot 2 (21*x),←Nat.mul_assoc] at hb
  have hp := Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_right hb (positive (by omega))) hv
  have ht := Nat.mul_lt_mul_of_pos_right hp (positive (by omega : 0<15*x))
  rw [show 30*x=2*(15*x) by omega,←quot 2 (15*x)]
  apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 (21*x)*Q 2 (35*x))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (by ac_rfl)))

theorem Prior.ratio_lower (h : Prior n) (hy : 0<y) (hc : OddSupport 3 5 7 y)
    (hd : 210*y≤42*x) (hn : 35*x<n)
    (hu : a (21*x)*a (35*x)<c*modulus (210*y)) :
    a (21*y)*a (35*y)*a (35*x)<c*(a (21*x)*a (15*x)) := by
  have hv := ratio_top hy hc (by omega : 210*y≤2*(21*x)) hu
  have ha := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<15*y) (.inr (by decide)) (by omega)
  have hb := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : 2*(21*y)≤3*(15*y))))
    (Nat.le_trans ha (Nat.mul_le_mul_right _ (term_mono (by omega : 2*(3*(15*y))≤21*x))))
  rw [←quot 2 (15*y),←quot 2 (21*y),Nat.mul_right_comm (Q 2 (15*y))] at hb
  have hp := Nat.le_of_mul_le_mul_right hb (positive (by omega))
  have hq := Nat.mul_le_mul hp (term_mono (by omega : 2*(35*y)≤15*x))
  rw [←quot 2 (35*y)] at hq
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hv (Nat.mul_pos
    (positive (by omega : 0<21*y)) (positive (by omega : 0<35*y))))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ hq)

end A211384Rounding
#print axioms A211384Rounding.ratio_top
#print axioms A211384Rounding.Prior.ratio_middle
#print axioms A211384Rounding.Prior.ratio_lower
