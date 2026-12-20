import A211384Track22FiniteHalfSmall

/-!
# Four-prime moduli up to the doubled index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.half_four (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hi : p<r) (hj : r<s) (hk : s<t) (hx : 0<x) (hc : SpanSupport p r s t x)
    (hd : p*(r*(s*(t*x)))≤2*w) (hn : 2*w+420<n) (hw : 3000≤w) :
    8*(p*(r*(s*(t*x))))*modulus (p*(r*(s*(t*x))))≤a w^3 := by
  rw [Nat.pow_succ,Nat.pow_two]
  have hl := hp.large
  have hf := lane_small_prime hs (by omega)
  have hu := Nat.mul_pos (by omega : 0<s) (Nat.mul_pos (by omega : 0<t) hx)
  apply Nat.le_of_mul_le_mul_right _ (positive hu)
  apply Nat.le_trans (corner_lcm hp hi hj hk (by omega) hx hc)
  by_cases he : p=2
  · subst p
    let y := (2*w+419)/420
    have hy : 2*w≤420*y ∧ 420*y≤2*w+420 ∧ 165*y≤w ∧ 105*y≤w := by unfold y;omega
    have hb := h.corner_even hr hs ht hi hj hk hx (by omega : 2*(r*(s*(t*x)))≤420*y) (by omega)
    have hc' := Nat.le_trans hb (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (term_mono hy.2.2.1) (term_mono hy.2.2.2)))
    have ha := Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤w)) hc'
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))
  by_cases hh : p<7
  · have hb := h.half_small hp hr hs ht (by omega) hh hi hj hk hx hd (by omega)
    have hv := Nat.mul_le_mul_right (r*(s*(t*x))) (by omega : 3≤p)
    have ha := Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤w)) hb
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))
  have ht' : 1<s*(t*x) := Nat.lt_of_lt_of_le hs.large (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hx))
  have hb := h.half_odd_large hp hr (by omega) hi ht' hd (by omega)
  have h₁ := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (t*x) hj.le)
  have h₂ := Nat.mul_le_mul_left p (Nat.mul_le_mul_left r (Nat.mul_le_mul_right x hk.le))
  have h₃ := Nat.mul_le_mul_right (r*(s*(t*x))) (by omega : 2≤p)
  rw [Nat.pow_succ,Nat.pow_two] at hb
  have ha := Nat.mul_le_mul (term_mono (by omega : r*(s*(t*x))≤w))
    (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) (term_mono h₁))
      (term_mono (Nat.le_trans h₂ h₁))) hb)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ha (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.half_four
