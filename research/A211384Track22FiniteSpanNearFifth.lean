import A211384Track22FiniteSpanNearEven

/-!
# At least five distinct primes in one of two predecessor positions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem SpanNear.ordered {b : Nat} (h : SpanNear x v b d) (hc : SpanHalf x v)
    (hv : 0<v) (fr : Factor d r) (fs : Factor d s) (ft : Factor d t)
    (hl : 2<r) (hi : r<s) (hj : s<t) :
    11≤r ∧ 17≤s ∧ 19≤t := by
  have h₁ := h.odd hc hv fr (by omega)
  have h₂ := h.odd hc hv fs (by omega)
  have h₃ := lane_small_prime fr.prime (by omega)
  have h₄ := lane_small_prime fs.prime (by omega)
  have h₅ := lane_small_prime ft.prime (by omega)
  omega

theorem Prior.span_near_fifth {b : Nat} (h : Prior n) (hc : SpanHalf x v)
    (hv : 0<v) (hn : 210*x≤n) (hb : SpanSmallFee x b) (hd : SpanNear x v b d) :
    FifthFactor d := by
  have hx : 11≤x ∧ x≤13*v := by clear hb;unfold SpanHalf at hc;omega
  have hi := hd.1
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hp,hr,hs⟩ := h.span_near_four hd hc hv hn hb.small
  obtain ⟨y,he⟩ := fp.four fr fs ft hp hr hs
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at he
  have hh : 0<p*(r*(s*(t*y))) := by omega
  have hy := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hh)))
  have h₀ := fp.prime.large
  have h₁ := hd.ordered hc hv fr fs ft (by omega) hr hs
  by_cases hc' : SpanSupport p r s t y
  · have hh' := hd.2
    rw [he] at hh'
    by_cases ht : p=2
    · subst p
      exact False.elim (Nat.not_lt_of_ge (h.span_near_even hc hb hx.1 hn (by omega)
        h₁.1 hr h₁.2.1 h₁.2.2 hy hc') hh')
    exact False.elim (Nat.not_lt_of_ge (h.span_near_odd hb.small hn (by omega)
      fp.prime fr.prime.large fs.prime.large ft.prime.large (hd.odd hc hv fp ht).1
      hp hr hs hy hc' hx.2) hh')
  unfold SpanSupport at hc'
  push Not at hc'
  obtain ⟨j,hj,hj',hj'',ha,hb',hd'⟩ := hc'
  have hf : Factor d j := ⟨hj,by rw [he];exact Nat.dvd_trans hj'' (Nat.dvd_mul_left ..)⟩
  exact five_ordered fp fr fs ft hf hp hr hs hj' ha hb' hd'

end A211384Rounding
#print axioms A211384Rounding.SpanNear.ordered
#print axioms A211384Rounding.Prior.span_near_fifth
