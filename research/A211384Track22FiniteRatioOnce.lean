import A211384Track22FiniteRatioDouble

/-!
# The exceptional support cannot occur twice
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.ratio_once (h : Prior n) (hx : 0<x) (hc : OddSupport 3 5 7 x)
    (hd : 210*x≤2*u) (he : 5*(210*x)≤6*v) (hn : v<n)
    (hu : a u*a v<b*modulus (210*x)) (hy : 0<y) (hc' : OddSupport 3 5 7 y)
    (hd' : 210*y≤42*x) (hu' : a (21*x)*a (35*x)<c*modulus (210*y)) :
    a (21*y)*a (35*y)<b*c := by
  have hl := h.ratio_lower hy hc' hd' (by omega) hu'
  have hm := h.ratio_middle hx hc hd he hn hu
  have ha := Nat.lt_of_lt_of_le hm (Nat.mul_le_mul_left _ (term_mono (by omega : 30*x≤35*x)))
  apply Nat.lt_of_mul_lt_mul_right (a:=a (35*x))
  refine Nat.lt_of_lt_of_le hl ?_
  rw [Nat.mul_comm b, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_of_lt ha)

theorem ratio_tiny (hy : 0<y) (hh : RatioPay n (210*y) b) (hn : 21*y<n) :
    b≤a (21*y) := by
  apply hh.1 _ _ hn
  rw [Nat.pow_succ]
  exact Nat.le_trans (by omega : 210*y≤5*(2*(21*y))) (Nat.mul_le_mul_right _
    (Nat.le_trans (by omega : 5≤2*(21*y)) (Nat.le_self_pow (by decide : 2≠0) _)))

theorem Prior.ratio_deeper (h : Prior n) (hx : 0<x) (hc : OddSupport 3 5 7 x)
    (hd : 210*x≤2*u) (he : 5*(210*x)≤6*v) (hn : v<n)
    (hu : a u*a v<b*modulus (210*x)) (hw : 6*b≤a (21*x))
    (hl : ∀ j, 35*x<j → j≤42*x → RatioPay n j (b*j)) :
    ∃ j, 35*x<j ∧ j≤42*x ∧ SpanOdd j ∧
      a (21*x)*a (35*x)<b*j*modulus j := by
  have hh := h.ratio_last hx hc hd he hn hu
  have hr := Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_right _ (by omega : b≤2*b))
  obtain ⟨j,hj,hj',hj''⟩ := lane_modulus (by omega) (by omega) hw (by omega) hr
  have hb := hl j hj hj'
  refine ⟨j,hj,hj',?_,hj''⟩
  rcases h.ratio_span (by omega) (by omega) (by omega) (by omega) hb hj'' with ha|⟨y,rfl,hy,hy',_⟩
  · exact ha
  have hi := h.ratio_once hx hc hd he hn hu hy hy' hj' hj''
  have ha := ratio_tiny hy hb (by omega)
  have hg := Nat.le_trans (Nat.le_mul_of_pos_right b (by omega : 0<210*y)) ha
  exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul hg (Nat.le_trans ha
    (term_mono (by omega : 21*y≤35*y)))) hi)

end A211384Rounding
#print axioms A211384Rounding.Prior.ratio_once
#print axioms A211384Rounding.ratio_tiny
#print axioms A211384Rounding.Prior.ratio_deeper
