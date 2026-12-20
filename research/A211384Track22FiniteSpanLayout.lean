import A211384Track22FiniteSpanRectangle

/-!
# Comparing two rectangle bases against the three available denominators
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_layout (h : Prior n) (hx : 0<x)
    {l i j g : Nat} (hf : SpanLayout p r s t l i j k m f g)
    (hd : p*(r*(s*(t*x)))≤2*u) (he : 5*(p*(r*(s*(t*x))))≤6*v) (hn : v<n) :
    a ((r*(s*t))*x)*a ((p*(s*t))*x)*a ((p*(r*t))*x)*a ((p*(r*s))*x) ≤
    a u*a v*a (i*x)*a (j*x) := by
  have hh := Nat.mul_le_mul_right x (Nat.div_mul_le_self (p*(r*(s*t))) 2)
  have hl := Nat.mul_le_mul_right x (Nat.div_mul_le_self (5*(p*(r*(s*t)))) 6)
  rw [Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hh
  rw [Nat.mul_comm _ 6,Nat.mul_assoc,Nat.mul_assoc 5,Nat.mul_assoc p,
    Nat.mul_assoc r,Nat.mul_assoc s] at hl
  have ha : p*(r*(s*t))/2*x≤u := by omega
  have hb : 5*(p*(r*(s*t)))/6*x≤v := by omega
  have hu : p*(r*(s*t))/2*x<n := by omega
  have hv : 5*(p*(r*(s*t)))/6*x<n := by omega
  simp only [SpanLayout,SpanTiles] at hf
  split at hf
  · simp only at hf
    have hu' := h.span_box hx hf.1 ha hu
    have hv' := h.span_box hx hf.2 hb hv
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul hu' hv')
      (Nat.le_of_eq (by ac_rfl)))
  split at hf
  · simp only at hf
    have hu' := h.span_box hx hf.1 ha hu
    have hv' := h.span_box hx hf.2 hb hv
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul hu' hv')
      (Nat.le_of_eq (by ac_rfl)))
  simp only at hf
  have hu' := h.span_box hx hf.1 ha hu
  have hv' := h.span_box hx hf.2 hb hv
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul hu' hv')
    (Nat.le_of_eq (by ac_rfl)))

theorem Prior.span_layout_loss (h : Prior n) (hp : IsPrime p)
    (hr : 1<r) (hs : 1<s) (ht : 1<t) (hx : 0<x)
    {l i j g : Nat} (hf : SpanLayout p r s t l i j k m f g)
    (hc : SpanSupport p r s t x) (hd : p*(r*(s*(t*x)))≤2*u)
    (he : 5*(p*(r*(s*(t*x))))≤6*v) (hn : v<n)
    (hu : a u*a v<w*modulus (p*(r*(s*(t*x))))) :
    a ((r*s)*x)*a ((r*t)*x)*a ((s*t)*x)<w*a (i*x)*a (j*x) := by
  have hh := Nat.le_trans (span_lcm hp hr hs ht hx hc) (h.span_layout hx hf hd he hn)
  obtain ⟨ha,hb⟩ : 1 < i ∧ 1<j := by
    simp only [SpanLayout,SpanTiles] at hf
    split at hf
    · exact ⟨hf.1.2.2.2.1,hf.2.2.2.2.1⟩
    split at hf <;> exact ⟨hf.1.2.2.2.1,hf.2.2.2.2.1⟩
  have hv := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hu
    (positive (Nat.mul_pos (by omega : 0 < i) hx))) (positive (Nat.mul_pos (by omega : 0<j) hx))
  apply Nat.lt_of_mul_lt_mul_left (a:=modulus (p*(r*(s*(t*x)))))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
    (Nat.lt_of_le_of_lt hh (Nat.lt_of_lt_of_le hv (Nat.le_of_eq (by ac_rfl))))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_layout
#print axioms A211384Rounding.Prior.span_layout_loss
