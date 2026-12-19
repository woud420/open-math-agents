import A211384Track22FiniteTernaryPair

/-!
# Two short intervals for the modulus with factors three, five, eleven, thirteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.ternary_eleven (h : Prior n) (hx : 0<x) (hc : SpanSupport 3 5 11 13 x)
    (hd : 2145*x≤2*u) (he : 5*(2145*x)≤6*v) (hn : v<n)
    (hu : a u*a v<b*modulus (2145*x)) :
    a (55*x)*a (65*x)*a (143*x)<b^2*a (147*x) := by
  have hh := span_delete threePrime (by decide : 1<5) (by decide : 1<11) (by decide : 1<13) hx hc
  rw [show 5*(11*(13*x))=715*x by omega,show 11*(13*x)=143*x by omega,
    show 5*(13*x)=65*x by omega,show 5*(11*x)=55*x by omega] at hh
  let c := Q 3 (55*x)*Q 3 (65*x)*Q 3 (143*x)
  have hv : a v<b*c := by
    apply Nat.lt_of_mul_lt_mul_left (a:=a (715*x))
    rw [show 2145*x=3*(715*x) by omega,←pitch (by decide) (by omega)] at hu
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (term_mono (by omega : 715*x≤u)))
      (Nat.lt_of_lt_of_le hu ?_)
    unfold c
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh))
      (Nat.le_of_eq (by ac_rfl))
  have hp := Nat.pow_lt_pow_left hv (by decide : 2≠0)
  rw [Nat.mul_pow] at hp
  apply Nat.lt_of_mul_lt_mul_left (a:=c^2)
  exact Nat.lt_of_le_of_lt (h.ternary_pair hx he hn) (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hp (positive (by omega))) (Nat.le_of_eq (by ac_rfl)))

theorem ternary_split (hx : 0<x)
    (hu : a (55*x)*a (65*x)*a (143*x)<b^2*a (147*x))
    (hb : 6*b^2≤a (74*x)) :
    ∃ j w y, 65*x<j ∧ j≤147*x ∧ j≤2*w ∧ 5*j≤6*y ∧ y≤143*x ∧ w≤74*x ∧
      a w*a y<b^2*j*modulus j := by
  have hp := positive (by omega : 0<55*x)
  have hl : 0<b^2 := Nat.pos_of_mul_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) hu)
  by_cases ht : a (55*x)*a (65*x)<a (74*x)
  · have hh := Nat.lt_of_lt_of_le ht (Nat.le_mul_of_pos_left _ (by omega : 0<2*1))
    have ha : 6*1≤a (55*x) := Nat.le_trans (by decide : 6*1≤a 4) (term_mono (by omega : 4≤55*x))
    obtain ⟨j,hj,hj',hj''⟩ := lane_modulus (by omega) (by omega) ha (by omega) hh
    exact ⟨j,55*x,65*x,hj,by omega,by omega,by omega,by omega,by omega,
      Nat.lt_of_lt_of_le hj'' (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))⟩
  have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_not_lt ht)) hu
  have ha := Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _
    (by decide : 0<2)))
  obtain ⟨j,hj,hj',hj''⟩ := lane_modulus (by omega) (by omega) hb (by omega) ha
  exact ⟨j,74*x,143*x,by omega,hj',by omega,by omega,Nat.le_refl _,Nat.le_refl _,hj''⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.ternary_eleven
#print axioms A211384Rounding.ternary_split
