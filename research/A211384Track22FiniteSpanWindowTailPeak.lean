import A211384Track22FiniteSpanWindowTailList

/-!
# A predecessor obstruction for binary peaks with no five-prime window
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_tail_near (h : Prior n) (hx : SpanHalf x v) (hv : 0<v)
    (ht : ¬SpanFiveWindow (58^4) (210*x)) (hn : 210*x≤n)
    (he : a (210*x)=modulus (210*x)) (hf : a (420*x)=modulus (420*x))
    (hh : a (210*x-1)^3<8*a (420*x)) :
    ∃ b, 0<b ∧ SpanThreeRest x v b ∧ SpanTailPay x v b ∧ SpanNearFive x v b := by
  obtain ⟨l,ho,hs,hl,hb,hc⟩ := span_tail_list hx hv ht
  have hp := h.span_tail_pay hn hx hv ho hs hl
  have hh' := h.span_three_narrow (by unfold SpanHalf at hx;omega) hv hb
    (by have := hp.paid;omega) hn hc he hf hh
  exact ⟨_,hb,hc,hp,h.span_tail_minimum hv hn hp hh'⟩

def SpanTailPeak (d : Nat) := ∃ x v b, d=210*x ∧ 0<v ∧ 0<b ∧ SpanThreeRest x v b ∧
  SpanTailPay x v b ∧ SpanNearFive x v b

theorem Peak.span_tail_peak (h : Peak 2 q d) (hx : 26≤d)
    (hs : (test 2 q d).oneSided (a (d-1)+2))
    (hf : (test 2 q d).fits (a (d-1)+2))
    (hh : a (d-1)<2*(slots 2 q d+1)) (ht : ¬SpanFiveWindow (58^4) d) :
    SpanTailPeak d := by
  have he : ∃ x v, d=210*x ∧ 0<v ∧ SpanHalf x v := by
    rcases h.span_five_peak hx hs hf hh with ⟨v,rfl⟩|⟨v,rfl⟩|hi
    · exact ⟨11*v,v,by omega,by omega,.inl rfl⟩
    · exact ⟨13*v,v,by omega,by omega,.inr rfl⟩
    exact False.elim (ht (hi.weaken (by split_ifs <;> decide)))
  obtain ⟨x,v,rfl,hv,he⟩ := he
  have hn := Nat.le_mul_of_pos_left (210*x) (by have := h.pair.right.large;omega : 0<2*q)
  have hc := (h.high_slot hx hs hf hh).1
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hu := (h.binary_odd_high hx hs hf hh).2
  rw [show 2*(210*x)=420*x by omega] at hb hu
  obtain ⟨b,hb'⟩ := h.before.span_tail_near he hv ht hn ha hb hu
  exact ⟨x,v,b,rfl,hv,hb'⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.span_tail_near
#print axioms A211384Rounding.Peak.span_tail_peak
