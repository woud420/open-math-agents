import A211384Track22FiniteSquareBinarySelect

/-!
# Order on every complete doubling grid
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

private theorem binary_power_fit (hb : 0<b) :
    ∃ j, 8*b*b<2^j ∧ 2^j≤24*b*b := by
  let m := 8*b*b
  refine ⟨Nat.log 2 m+1,Nat.lt_pow_succ_log_self (by decide) m,?_⟩
  have hh := Nat.pow_log_le_self 2 (by unfold m;positivity : m≠0)
  rw [Nat.pow_succ]
  unfold m at *
  nlinarith

theorem BinaryGrid.grid_order (h : BinaryGrid r z w) (hn : Prior n)
    (hz : 1<z)
    (hx : 0<x) (hy : 0<y) (hc : 0<c) (hd : 0<d)
    (hx' : x≤b) (hy' : y≤b) (hc' : c≤b) (hd' : d≤b)
    (hh : x*y<c*d) (hw : 576*b^5≤w) (hl : w*z<n) :
    a (x*z)*a (y*z)<a (c*z)*a (d*z) := by
  obtain ⟨j,hm,hr'⟩ := binary_power_fit (by omega : 0<b)
  let m := 2^j
  have hm' : 0<m := Nat.pow_pos (by decide)
  have hv : m*(m*b)≤w := by
    rw [←Nat.mul_assoc]
    have hi := Nat.mul_le_mul_right b (Nat.mul_le_mul hr' hr')
    have he : 24*b*b*(24*b*b)*b=576*b^5 := by
      rw [show 5=2+2+1 by decide,Nat.pow_succ,Nat.pow_add,Nat.pow_two]
      rw [Nat.mul_assoc 24 b b,Nat.mul_mul_mul_comm 24 (b*b) 24,Nat.mul_assoc (24*24)]
    rw [he] at hi
    exact Nat.le_trans hi hw
  have h₁ := Nat.le_mul_of_pos_left (m*b) hm'
  have h₂ := Nat.mul_le_mul_left m (Nat.mul_le_mul_left m hd')
  have h₃ := Nat.mul_le_mul_left m hx'
  have h₄ := Nat.mul_le_mul_left m hy'
  have hcz := Nat.le_mul_of_pos_left z hc
  have hu := Nat.le_of_eq (h.power hx (Nat.le_trans h₃ (Nat.le_trans h₁ hv) : 2^j*x≤w)).symm
  have ht := Nat.le_of_eq (h.power hy (Nat.le_trans h₄ (Nat.le_trans h₁ hv) : 2^j*y≤w)).symm
  obtain ⟨i,hi,ho,h₅,h₆⟩ := offset_odd_ceil (Nat.mul_pos hm' hx) hc
  obtain ⟨k,hk,_,h₇,h₈⟩ := offset_odd_ceil (Nat.mul_pos hm' hy) hc
  have he := offset_plan hc hm hx' hy' hc' hh h₆ h₈
  have hf := Nat.mul_lt_mul_of_pos_right he (by omega : 0<z)
  rw [Nat.mul_assoc,Nat.mul_assoc, Nat.mul_assoc m,Nat.mul_assoc m] at hf
  have h₉ := hn.product hi hk (by omega : 1<c*z) (.inl ho)
    (Nat.lt_trans hf (Nat.lt_of_le_of_lt (by rw [←Nat.mul_assoc m,←Nat.mul_assoc, Nat.mul_assoc m m]; exact Nat.mul_le_mul_right z (Nat.le_trans h₂ hv)) hl))
  have ha' := Nat.mul_le_mul_right z h₅
  have hb' := Nat.mul_le_mul_right z h₇
  rw [Nat.mul_assoc,Nat.mul_assoc] at ha' hb'
  have hg := Nat.mul_le_mul (Nat.le_trans hu (term_mono ha'))
    (Nat.le_trans ht (term_mono hb'))
  have hh' := Nat.le_of_eq (h.power hd
    (by rw [Nat.pow_add,Nat.mul_assoc];exact Nat.le_trans h₂ hv : 2^(j+j)*d≤w))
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
#print axioms A211384Rounding.BinaryGrid.grid_order
