import A211384Track22FiniteRatioOnce

/-!
# A pointwise reduction from the support 2, 3, 5, 7
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem lane_point_modulus (hx : 14≤x)
    (hr : a (21*x)*a (35*x)<4*a (42*x)) :
    ∃ j, 35*x<j ∧ j≤42*x ∧ a (21*x)*a (35*x)<j*modulus j := by
  apply Classical.byContradiction
  intro he
  have hu := small_linear (by omega : 2≤35*x) (by omega : 35*x≤42*x)
    (b:=35*x) (c:=a (21*x)*a (35*x)) fun d hd hl =>
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hd))
        (Nat.le_of_not_lt fun hv=>he ⟨d,hd,hl,hv⟩)
  have ha := Nat.mul_lt_mul_of_pos_left hr (by omega : 0<35*x)
  rw [Nat.mul_left_comm _ 4] at ha
  have hb : 20≤a (21*x) := by have := above (by omega : 1<21*x);omega
  have hw := Nat.mul_le_mul_left (35*x) (Nat.mul_le_mul_right (a (35*x)) hb)
  rw [Nat.mul_left_comm _ 20] at hw
  rw [show 42*x-35*x=7*x by omega] at hu
  rw [Nat.mul_assoc 7] at hu
  rw [Nat.mul_assoc 35, Nat.mul_assoc 35] at hw ha hu
  omega

theorem Prior.lane_point (h : Prior n) (hx : 14≤x) (hc : OddSupport 3 5 7 x)
    (hd : 210*x≤2*u) (he : 5*(210*x)≤6*v) (hn : v<n)
    (hu : a u*a v<4*modulus (210*x)) :
    ∃ j, 35*x<j ∧ j≤42*x ∧ 2869≤j ∧ SpanOdd j ∧
      a (21*x)*a (35*x)<j*modulus j := by
  have hh := h.ratio_last (by omega) hc hd he hn hu
  obtain ⟨j,hj,hj',hj''⟩ := lane_point_modulus hx hh
  have hi := small_large (by omega) (by omega) (by omega) hj''
  refine ⟨j,hj,hj',hi,?_,hj''⟩
  rcases h.span_alternative (by omega) (by omega) (by omega) (by omega) hj'' with
    ha|⟨y,rfl,hy,hy',_⟩
  · exact ha
  have hw := h.ratio_once (by omega) hc hd he hn hu (by omega) hy' hj' hj''
  have ha := h.small_square (by omega : 58≤21*y) (by omega)
  have hb := Nat.mul_le_mul_left (21*y) (by omega : 40≤21*y)
  rw [Nat.mul_comm _ 40] at hb
  have ht := Nat.le_mul_of_pos_right (a (21*y)) (positive (by omega : 0<35*y))
  omega

end A211384Rounding
#print axioms A211384Rounding.lane_point_modulus
#print axioms A211384Rounding.Prior.lane_point
