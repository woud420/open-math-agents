import A211384Track22FourBoundThirteenLarge

/-!
# A second compression through thirteen times the middle pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_thirteen_shift (h : Prior n) (hy : 1000≤y) (hz : 4*y+1000≤z)
    (hu : 2*z+1000≤13*y) (hn : 100*z<n) (hb : Q 2 (13*y)≤b)
    (ha : Q 13 x≤b^2*Q 5 ((z+4)/5)) (ha' : Q 13 x≤b^2*Q 5 ((21*z+99)/100)) :
    ∃ d, 83*z≤10*d ∧ 3*d≤26*z ∧ Q 13 x≤b^3*Q 3 d := by
  have aux (v i j w : Nat) (hv : 1<v) (hi : 0<i) (hj : 0<j)
      (hw : w≤i*v) (hs : 5*(i*v)≤2*(13*y)) (ht : 13*y≤3*w)
      (hl : 83*z≤10*(j*w)) (hg : 3*(j*w)≤26*z) (hc : Q 13 x≤b^2*Q 5 v) :
      ∃ d, 83*z≤10*d ∧ 3*d≤26*z ∧ Q 13 x≤b^3*Q 3 d := by
    have h₁ := h.fo_compress hv (by decide : 0<5) hi (.inl (by decide)) hw hs ht (by omega) hb
    have h₂ := h.row (by decide : 0<3) hj (by omega : 1<w) (.inl (by decide)) (by omega)
    refine ⟨j*w,hl,hg,?_⟩
    rw [Nat.pow_succ b 2,Nat.mul_assoc]
    exact Nat.le_trans hc (Nat.mul_le_mul_left _ (Nat.le_trans h₁ (Nat.mul_le_mul_left _ h₂)))
  by_cases h42 : 10*z+100≤42*y
  · exact aux ((z+4)/5) 6 8 ((26*z)/24) (by omega) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) ha
  by_cases h49 : 10*z+100≤49*y
  · exact aux ((21*z+99)/100) 5 8 (5*((21*z+99)/100)) (by omega) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) ha'
  by_cases h51 : 10*z+100≤51*y
  · exact aux ((z+4)/5) 5 9 ((26*z)/27) (by omega) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) ha
  by_cases h52 : 10*z+100≤52*y
  · exact aux ((z+4)/5) 5 10 ((26*z)/30) (by omega) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) ha
  by_cases h61 : 10*z+100≤61*y
  · exact aux ((21*z+99)/100) 4 10 (4*((21*z+99)/100)) (by omega) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) ha'
  exact aux ((z+4)/5) 4 11 ((26*z)/33) (by omega) (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by omega) ha

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_thirteen_shift
