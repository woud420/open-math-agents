import A211384Track22OffsetLFlat

/-!
# Lowering the cost of a large semiprime by moving both factors to multiples of fourteen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_odd_ceil (hr : 0<r) (hb : 0<b) :
    ∃ m, 0<m ∧ ¬2∣m ∧ r≤m*b ∧ m*b≤r+2*b := by
  obtain ⟨m,hm,hi,hh⟩ := ceil_mul hb hr
  by_cases he : 2∣m
  · exact ⟨m+1,by omega,by omega,by rw [Nat.add_mul,Nat.one_mul];omega,
      by rw [Nat.add_mul,Nat.one_mul];omega⟩
  exact ⟨m,hm,he,hi,by omega⟩

theorem offset_lift_size (hr : 2000≤r) (hs : 2000≤t) (hz : 2000*z≤r)
    (hi : i*14≤r+28) (hj : j*14≤t+28) : 13*(i*(j*14)+z)<r*t := by
  have hh := Nat.mul_le_mul (show 100*(i*14)≤102*r by omega)
    (show 100*(j*14)≤102*t by omega)
  rw [Nat.mul_mul_mul_comm 100,Nat.mul_mul_mul_comm 102,
    show i*14*(j*14)=14*(i*(j*14)) by ac_rfl] at hh
  have hu := Nat.mul_le_mul_left r hs
  rw [Nat.mul_comm r 2000] at hu
  omega

theorem Prior.offset_lift_pair (h : Prior n) (hr : IsPrime r) (hs : IsPrime t)
    (hx : 2000≤r) (hy : 2000≤t) (hz : 2000*z≤r)
    (hn : r*t<n) : ∃ x, 0<x ∧ 13*(x+z)<r*t ∧ modulus (r*t)≤39*a x := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := offset_odd_ceil (by omega : 0<r) (by decide : 0<14)
  obtain ⟨j,hj,_,h₃,h₄⟩ := offset_odd_ceil (by omega : 0<t) (by decide : 0<14)
  have hh := offset_lift_size hx hy hz h₂ h₄
  have hv := h.product hi hj (by decide : 1<14) (.inl ho) (by omega)
  rw [show a 14=39 by decide,Nat.mul_comm _ 39] at hv
  exact ⟨i*(j*14),Nat.mul_pos hi (Nat.mul_pos hj (by decide)),hh,
    Nat.le_trans (semi_mod hr hs) (Nat.le_trans (Nat.mul_le_mul (term_mono h₁)
      (term_mono h₃)) hv)⟩

end A211384Rounding
#print axioms A211384Rounding.offset_odd_ceil
#print axioms A211384Rounding.offset_lift_size
#print axioms A211384Rounding.Prior.offset_lift_pair
