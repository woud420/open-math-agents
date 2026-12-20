import A211384Track22FiniteSpanTenths

/-!
# At most a factor of ten in the one-third reduction
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_ten (h : Prior n) (hi : 841≤d)
    (hd : d≤3*u) (he : 5*d≤6*v) (hn : v<n) (hn' : u<n)
    (hw : ThirdRange n d (w*d^2) 10) (hu : a u*a v<w*modulus d) :
    FourWindow n d (w*d^2) 10 := by
  have hp := Nat.le_mul_of_pos_right w (by omega : 0<d)
  have hl := Nat.mul_le_mul_left w (Nat.le_self_pow (by decide : 2≠0) d)
  have hh := (hw.self (by decide)).weaken hl
  rcases h.third_outcome (by omega) hd he hn hn' (hh.weaken hp) hu with ha|⟨x,rfl,hx,hc⟩|⟨x,rfl,hx,hc⟩
  · exact ⟨d,u,v,by omega,by omega,hd,by omega,.inr he,hn',hn,ha,
      Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right _ (Nat.le_trans hp hl))⟩
  · have hb := Nat.le_trans (Nat.mul_le_mul_left w (by omega : 2≤30*x))
      (hh.lower (by omega : 2≤3*x) (by omega) (by omega))
    rw [Nat.mul_comm w] at hb
    obtain ⟨j,hj,hj',hj''⟩ := tenths_thirty hx hc hd (by omega) hu hb
    have ha := Nat.lt_of_lt_of_le hj'' (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.mul_le_mul_left w (by omega : j≤30*x)) hl))
    have hf := h.ratio_four (by omega) (by omega) (by omega) (by omega)
      (hw j (by omega) (by omega)).1 ha
    exact ⟨j,3*x,5*x,by omega,by omega,by omega,by omega,.inl (by omega),by omega,by omega,hf,ha⟩
  have hb := Nat.le_trans (Nat.mul_le_mul_left w (by omega : 2≤70*x))
    (hh.lower (by omega : 2≤5*x) (by omega) (by omega))
  rw [Nat.mul_comm w] at hb
  obtain ⟨j,hj,hj',hj''⟩ := tenths_seventy hx hc hd (by omega) hu hb
  have ha := Nat.lt_of_lt_of_le hj'' (Nat.mul_le_mul_right _
    (Nat.le_trans (Nat.mul_le_mul_left w (by omega : j≤70*x)) hl))
  have hf := h.span_tenths (by omega) (by omega) (by omega) (by omega) (by omega)
    (hw j (by omega) (by omega)) ha
  exact ⟨j,5*x,7*x,by omega,by omega,by omega,by omega,.inl (by omega),by omega,by omega,hf,ha⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.span_ten
