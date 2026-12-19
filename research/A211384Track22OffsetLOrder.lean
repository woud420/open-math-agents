import A211384Track22OffsetLPadding

/-!
# Order preservation by amplification through an odd rectangle
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.offset_order (h : Prior n)
    (hx : 0<x) (hy : 0<y) (hc : 1<c)
    (hx' : x≤b) (hy' : y≤b) (hc' : c≤b)
    (hh : x*y<c*d) (hm : 8*b*b<m) (hn : m*(m*d)<n)
    (ha : r*a x≤a (m*x)) (hb : r*a y≤a (m*y))
    (hu : a (m*(m*d))≤r*(r*a d)) :
    a x*a y<a c*a d := by
  have h₀ : 0<m := by omega
  obtain ⟨i,hi,ho,h₁,h₂⟩ := offset_odd_ceil (Nat.mul_pos h₀ hx) (by omega : 0<c)
  obtain ⟨j,hj,_,h₃,h₄⟩ := offset_odd_ceil (Nat.mul_pos h₀ hy) (by omega : 0<c)
  have he := offset_plan (by omega : 0<c) hm hx' hy' hc' hh h₂ h₄
  have hf := h.product hi hj hc (.inl ho) (Nat.lt_trans he hn)
  have hg := Nat.mul_le_mul (Nat.le_trans ha (term_mono h₁))
    (Nat.le_trans hb (term_mono h₃))
  have hh' := gap (Nat.le_of_lt he)
  have hv := Nat.mul_lt_mul_of_pos_right
    (by omega : a (i*(j*c)) < r*(r*a d)) (positive (by omega : 0<c))
  have ht := Nat.lt_of_le_of_lt (Nat.le_trans hg hf) hv
  rw [show r*a x*(r*a y)=r*r*(a x*a y) by ac_rfl,
      show r*(r*a d)*a c=r*r*(a c*a d) by ac_rfl] at ht
  exact Nat.lt_of_mul_lt_mul_left ht

theorem offset_power_fit (hb : 0<b) :
    ∃ j, 8*b*b<3^j ∧ 3^j≤24*b*b := by
  have hw (n : Nat) (hn : 0<n) : ∃ j, n<3^j ∧ 3^j≤3*n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases he : n=0
      · subst n
        exact ⟨1,by decide⟩
      obtain ⟨j,h₁,h₂⟩ := ih (by omega)
      by_cases hw : n+1<3^j
      · exact ⟨j,hw,by omega⟩
      exact ⟨j+1,by rw [Nat.pow_succ'];omega,by rw [Nat.pow_succ'];omega⟩
  have hh := Nat.mul_pos (Nat.mul_pos (by decide : 0<8) hb) hb
  rw [show 24*b*b=3*(8*b*b) by rw [←Nat.mul_assoc,←Nat.mul_assoc]]
  exact hw _ hh

end A211384Rounding
#print axioms A211384Rounding.Prior.offset_order
#print axioms A211384Rounding.offset_power_fit
