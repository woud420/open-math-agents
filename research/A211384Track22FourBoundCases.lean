import A211384Track22FourBoundTriple

/-!
# A large endpoint forces comparable neighboring deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_cancel (hz : 0<z) (hx : 0<x) (hh : z*x*z≤b^9*t) (hm : t≤b*(z*(y*x))) :
    z≤b^10*y := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hz hx)
  rw [Nat.pow_succ b 9]
  have he := Nat.le_trans hh (Nat.mul_le_mul_left _ hm)
  exact Nat.le_trans he (Nat.le_of_eq (by ac_rfl))

theorem fb_second (hz : 0<z) (hy : 0<y) (ha : z^2≤b^4*t) (hb : y^2≤b^4*z)
    (hm : t≤b*(z*(y*x))) : y≤b^9*x := by
  rw [Nat.pow_two] at ha hb
  rw [Nat.mul_comm z (y*x)] at hm
  have hh := square_cancel hz ha hm
  rw [←Nat.pow_succ,Nat.mul_comm y x] at hh
  have he := square_cancel hy hb hh
  rw [←Nat.pow_add] at he
  exact he

theorem AboveTwo.fb_cases (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x y z t, Prior n → w≤x → 2*x+3≤y → 2*y+3≤z → 1000*z≤t →
      14*t<n → Q 2 x≤b → Q 2 y≤b → Q 2 z≤b → Q 2 (7*y)≤b → Q 2 (7*z)≤b →
      Q 2 t≤b → Q 2 (7*t)≤b → Q 7 t≤b*(Q 7 z*(Q 7 y*Q 7 x)) → y<14*x ∧ z<14*y := by
  obtain ⟨u,hu⟩ := hg.fo_separate b 10
  obtain ⟨v,hv⟩ := hg.fo_separate b 9
  refine ⟨u+v+1000,?_⟩
  intro n x y z t h hw hxy hyz ht hn hc hf he hl hk hi hj hm
  have hx := q_pos (by decide : 0<7) (by omega : 0<x)
  have hy := q_pos (by decide : 0<7) (by omega : 0<y)
  have hz := q_pos (by decide : 0<7) (by omega : 0<z)
  constructor
  · apply Nat.lt_of_not_ge
    intro hh
    have hh' := h.fb_triple (by omega) hh (by omega) ht hn hc hf he hk hi hj
    exact Nat.not_le_of_lt (hu n 7 y z h sevenPrime (by decide) (by omega) (by omega) hyz
      (by omega) hf he hk) (fb_cancel hz hx hh' hm)
  apply Nat.lt_of_not_ge
  intro hh
  have ha := h.fb_square (by omega : 1000≤z) (by omega : 14*z≤t) hn he hi hj
  have hb := h.fb_square (by omega : 1000≤y) hh (by omega) hf he hk
  exact Nat.not_le_of_lt (hv n 7 x y h sevenPrime (by decide) (by omega) (by omega) hxy
    (by omega) hc hf hl) (fb_second hz hy ha hb hm)

end A211384Rounding
#print axioms A211384Rounding.fb_cancel
#print axioms A211384Rounding.fb_second
#print axioms A211384Rounding.AboveTwo.fb_cases
