import A211384Track22FiniteSpanEvenThreeShrink

/-!
# Two short predecessor obstructions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanHalf (x v : Nat) :=
  x=11*v ∨ x=13*v

def SpanNarrow (x v b : Nat) := SpanHalf x v ∧
  a (105*x)≠modulus (105*x) ∧ ∃ d, SpanNear x v b d

theorem Prior.span_three_narrow {b : Nat} (h : Prior n)
    (hx : x=11*v ∨ x=13*v ∨ 15*v≤x) (hv : 0<v)
    (hb : 0<b) (h₀ : 8*b≤a (140*v)) (hn : 210*x≤n) (hc : SpanThreeRest x v b)
    (he : a (210*x)=modulus (210*x)) (hf : a (420*x)=modulus (420*x))
    (hh : a (210*x-1)^3<8*a (420*x)) : SpanNarrow x v b := by
  have hi : 11*v≤x := by omega
  have ha := term_mono (by omega : 140*v≤20*x)
  have hr : ¬15*v≤x := fun hr => Nat.not_lt_of_ge
    (h.span_three_reduce hr hv hb (by omega) hn hc he hf) hh
  exact ⟨by unfold SpanHalf;omega,h.span_three_nonreset hi hv hb h₀ hn hc he hf hh,
    h.span_three_near hi hv hb h₀ hn hc he hf hh⟩

theorem Prior.span_three_four (h : Prior n)
    (ht : FourCorner 3 5 7 t) (hv : 0<v)
    (hn : 210*x≤n) (hc : FourOddSupport 3 5 7 t (210*x)) (he' : x=t*v)
    (he : a (210*x)=modulus (210*x)) (hf : a (420*x)=modulus (420*x))
    (hh : a (210*x-1)^3<8*a (420*x)) : SpanNarrow x v 1 := by
  have hx : x=11*v ∨ x=13*v ∨ 15*v≤x := by
    rcases ht.2.2.2 with rfl|rfl|rfl|rfl <;> omega
  exact h.span_three_narrow hx hv (by decide)
    (by have := above (by omega : 1<140*v);omega) hn (SpanThreeRest.four hc he') he hf hh

theorem Prior.span_three_five (h : Prior n)
    (ht : FourCorner 3 5 7 t) (hu : 39≤u)
    (hv : 0<v) (hw : 0<w) (hn : 210*x≤n)
    (hc : SpanEvenCover 3 5 7 t u (105*x)) (he' : x=t*v) (hf' : x=u*w)
    (he : a (210*x)=modulus (210*x)) (hf : a (420*x)=modulus (420*x))
    (hh : a (210*x-1)^3<8*a (420*x)) : SpanNarrow x v (Q 3 (140*w)) := by
  have hx : x=11*v ∨ x=13*v ∨ 15*v≤x := by
    rcases ht.2.2.2 with rfl|rfl|rfl|rfl <;> omega
  have hb := q_pos (by decide : 0<3) (by omega : 0<140*w)
  have hk := Nat.mul_le_mul_right w hu
  have hh' := SpanThreeRest.five hc he' hf'
  by_cases hl : 15*v≤x
  · exact False.elim (Nat.not_lt_of_ge (h.span_three_reduce hl hv hb
      (SpanThreeRest.five_cost (by omega) hw) hn hh' he hf) hh)
  exact h.span_three_narrow hx hv hb (SpanThreeRest.five_large (by omega) hw) hn hh' he hf hh

end A211384Rounding
#print axioms A211384Rounding.Prior.span_three_narrow
#print axioms A211384Rounding.Prior.span_three_four
#print axioms A211384Rounding.Prior.span_three_five
