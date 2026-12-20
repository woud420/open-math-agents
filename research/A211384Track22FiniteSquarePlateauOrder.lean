import A211384Track22OffsetLCeilEscape

/-!
# Order on a common grid at a tripling record

The amplification cost depends on the indices after cancelling the
common factor. This gives a cutoff linear in the location of the record.
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem TripleCap.multiple (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (hi : 0< i) (hw : 3*(i*z)≤w)
    (hl : w<n) : Q 3 (i*z)=r := by
  have := Nat.le_mul_of_pos_left z hi
  exact Nat.le_antisymm (h _ (by omega) (by omega))
    (by rw [←hr];exact hn.row (by decide) hi hz (.inl (by decide)) (by omega))

private theorem grid_bound (hb : 0<b) (hx : x≤b)
    (hw : 576*b^5*z≤w) : 3*(x*z)≤w := by
  have ht := Nat.pow_le_pow_right hb (by decide : 1≤5)
  rw [Nat.pow_one] at ht
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right z (by omega : 3*x≤576*b^5)) hw

theorem TripleCap.grid_order (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r)
    (hx : 0<x) (hy : 0<y) (hc : 0<c) (hd : 0<d)
    (hx' : x≤b) (hy' : y≤b) (hc' : c≤b) (hd' : d≤b)
    (hh : x*y<c*d) (hw : 576*b^5*z≤w) (hl : w<n) :
    a (x*z)*a (y*z)<a (c*z)*a (d*z) := by
  obtain ⟨j,hm,hr'⟩ := offset_power_fit (by omega : 0<b)
  let m := 3^j
  have hm' : 0<m := Nat.pow_pos (by decide)
  have hv : m*(m*(b*z))≤w := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
    have hi := Nat.mul_le_mul_right b (Nat.mul_le_mul hr' hr')
    have he : 24*b*b*(24*b*b)*b=576*b^5 := by
      rw [show 5=2+2+1 by decide,Nat.pow_succ,Nat.pow_add,Nat.pow_two]
      rw [Nat.mul_assoc 24 b b,Nat.mul_mul_mul_comm 24 (b*b) 24,Nat.mul_assoc (24*24)]
    rw [he] at hi
    exact Nat.le_trans (Nat.mul_le_mul_right z hi) hw
  have h₁ := Nat.le_mul_of_pos_left (m*(b*z)) hm'
  have h₂ := Nat.mul_le_mul_left m (Nat.mul_le_mul_left m (Nat.mul_le_mul_right z hd'))
  have h₃ := Nat.mul_le_mul_left m (Nat.mul_le_mul_right z hx')
  have h₄ := Nat.mul_le_mul_left m (Nat.mul_le_mul_right z hy')
  have hxz := Nat.le_mul_of_pos_left z hx
  have hyz := Nat.le_mul_of_pos_left z hy
  have hcz := Nat.le_mul_of_pos_left z hc
  have hdz := Nat.le_mul_of_pos_left z hd
  have ha := h.multiple hn hz hr hx (grid_bound (by omega) hx' hw) hl
  have hb := h.multiple hn hz hr hy (grid_bound (by omega) hy' hw) hl
  have hu := hn.offset_scale_self (by omega) (Nat.lt_of_le_of_lt (Nat.le_trans h₃ (Nat.le_trans h₁ hv)) hl : 3^j*(x*z)<n) ha
  have ht := hn.offset_scale_self (by omega) (Nat.lt_of_le_of_lt (Nat.le_trans h₄ (Nat.le_trans h₁ hv)) hl : 3^j*(y*z)<n) hb
  obtain ⟨i,hi,ho,h₅,h₆⟩ := offset_odd_ceil (Nat.mul_pos hm' hx) hc
  obtain ⟨k,hk,_,h₇,h₈⟩ := offset_odd_ceil (Nat.mul_pos hm' hy) hc
  have he := offset_plan hc hm hx' hy' hc' hh h₆ h₈
  have hf := Nat.mul_lt_mul_of_pos_right he (by omega : 0<z)
  rw [Nat.mul_assoc,Nat.mul_assoc, Nat.mul_assoc m,Nat.mul_assoc m] at hf
  have h₉ := hn.product hi hk (by omega : 1<c*z) (.inl ho)
    (Nat.lt_trans hf (Nat.lt_of_le_of_lt h₂ (Nat.lt_of_le_of_lt hv hl)))
  have ha' := Nat.mul_le_mul_right z h₅
  have hb' := Nat.mul_le_mul_right z h₇
  rw [Nat.mul_assoc,Nat.mul_assoc] at ha' hb'
  have hg := Nat.mul_le_mul (Nat.le_trans hu (term_mono ha'))
    (Nat.le_trans ht (term_mono hb'))
  have hh' := h.power (by omega : 1<d*z)
    (by rw [Nat.pow_add,Nat.mul_assoc];exact Nat.le_trans h₂ hv : 3^(j+j)*(d*z)≤w)
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc] at hh'
  have h₁₀ := gap (Nat.le_of_lt hf)
  have h₁₁ := Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_lt_of_le (by omega : a (i*(k*(c*z)))<a (m*(m*(d*z)))) hh')
    (positive (by omega : 0<c*z))
  have h₁₂ := Nat.lt_of_le_of_lt (Nat.le_trans hg h₉) h₁₁
  rw [show r^j*a (x*z)*(r^j*a (y*z))=r^j*r^j*(a (x*z)*a (y*z)) by ac_rfl,
      show r^j*(r^j*a (d*z))*a (c*z)=r^j*r^j*(a (c*z)*a (d*z)) by ac_rfl] at h₁₂
  exact Nat.lt_of_mul_lt_mul_left h₁₂

end A211384Rounding
#print axioms A211384Rounding.TripleCap.multiple
#print axioms A211384Rounding.TripleCap.grid_order
