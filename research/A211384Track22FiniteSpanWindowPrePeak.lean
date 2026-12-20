import A211384Track22FiniteSpanWindowPreOdd

/-!
# A five-prime window at the peak or immediately before its half
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {b : Nat}

def SpanPreWindow (d : Nat) :=
  SpanFiveWindow 1296 d ∨
    (¬2∣d ∧ ∃ p, Factor d p ∧ 11≤p ∧ SpanAbove d p ∧ SpanFiveWindow ((2*p)^4) d)

theorem Prior.span_pre_window (h : Prior n) (hn : 210*x≤n) (hd : SpanNear x v b d)
    (hx : SpanHalf x v) (hv : 0<v) (hb : SpanTailPay x v b)
    (hf : FiveOdd d) : SpanPreWindow d := by
  by_cases he : 2∣d
  · obtain ⟨y,rfl⟩ := he
    exact .inl (h.span_pre_even hn hd hx hv hb hf)
  right
  classical
  have hm : ∃ p, Factor d p := by
    obtain ⟨p,_,_,_,_,fp,_⟩ := hf
    exact ⟨p,fp⟩
  have hp := Nat.find_spec hm
  have hh : 2<Nat.find hm := by
    have := hp.prime.large
    by_contra! hw
    apply he
    rw [show 2=Nat.find hm by omega]
    exact hp.dvd
  have h₁ := (hd.odd hx hv hp (by omega)).1
  have h₂ : SpanAbove d (Nat.find hm) := fun _ h' _ => Nat.find_min' hm h'
  refine ⟨he,Nat.find hm,hp,h₁,h₂,?_⟩
  generalize Nat.find hm=p at hp hh h₂ ⊢
  obtain ⟨hp,y,rfl⟩ := hp
  exact h.span_pre_odd hn hd hx hv hb hf hp hh h₂ he

def SpanPrePeak (z : Nat) := SpanFiveWindow (58^4) z ∨
  ∃ x v b d, z=210*x ∧ 0<v ∧ 0<b ∧ SpanHalf x v ∧ a (105*x)≠modulus (105*x) ∧
    SpanThreeRest x v b ∧ SpanTailPay x v b ∧ SpanNear x v b d ∧ SpanPreWindow d

theorem Peak.span_pre_peak (h : Peak 2 q d) (hx : 26≤d)
    (hs : (test 2 q d).oneSided (a (d-1)+2))
    (hf : (test 2 q d).fits (a (d-1)+2))
    (hh : a (d-1)<2*(slots 2 q d+1)) :
    SpanPrePeak d := by
  by_cases ht : SpanFiveWindow (58^4) d
  · exact .inl ht
  obtain ⟨x,v,b,he,hv,hb,hc,hp,hh',ha,_,_,_,u,hu,h₀,_⟩ := h.span_tail_peak hx hs hf hh ht
  have hn : 210*x≤2*q*d := by
    rw [←he]
    exact Nat.le_mul_of_pos_left d (by have := h.pair.right.large;omega)
  exact .inr ⟨x,v,b,u,he,hv,hb,hh',ha,hc,hp,hu,h.before.span_pre_window hn hu hh' hv hp h₀⟩

theorem Peak.span_pre_descent (h : Peak 2 q d) (hx : 26≤d) (hc : ¬Nat.Prime d)
    (hs : (test 2 q d).oneSided (a (d-1)+2))
    (hh : a (d-1)<2*(slots 2 q d+1)) (ht : ¬SpanPrePeak d) :
    FailedComposite 2 q d ∧ Earlier (2*q*d) :=
  h.test_descent hx hc fun hf=>ht (h.span_pre_peak hx hs hf hh)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_pre_window
#print axioms A211384Rounding.Peak.span_pre_peak
#print axioms A211384Rounding.Peak.span_pre_descent
