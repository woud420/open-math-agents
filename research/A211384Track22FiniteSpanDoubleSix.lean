import A211384Track22FiniteSpanDoubleFive

/-!
# Six distinct odd prime factors at an odd binary high-slot peak
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanSixOdd (d : Nat) :=
  ∃ p r s t u v, Factor d p ∧ Factor d r ∧ Factor d s ∧ Factor d t ∧ Factor d u ∧
    Factor d v ∧ 2<p ∧ p<r ∧ r<s ∧ s<t ∧ t<u ∧ u<v

theorem span_six_insert
    (fp : Factor d p) (fr : Factor d r) (fs : Factor d s)
    (ft : Factor d t) (fu : Factor d u) (fv : Factor d v)
    (hl : 2<p) (hr : p<r) (hs : r<s) (ht : s<t) (hu : t<u)
    (hv : 2<v) (h₁ : v≠p) (h₂ : v≠r) (h₃ : v≠s) (h₄ : v≠t) (h₅ : v≠u) :
    SpanSixOdd d := by
  by_cases ha : v<p
  · exact ⟨v,p,r,s,t,u,fv,fp,fr,fs,ft,fu,hv,ha,hr,hs,ht,hu⟩
  by_cases hb : v<r
  · exact ⟨p,v,r,s,t,u,fp,fv,fr,fs,ft,fu,hl,by omega,hb,hs,ht,hu⟩
  by_cases hc : v<s
  · exact ⟨p,r,v,s,t,u,fp,fr,fv,fs,ft,fu,hl,hr,by omega,hc,ht,hu⟩
  by_cases hd : v<t
  · exact ⟨p,r,s,v,t,u,fp,fr,fs,fv,ft,fu,hl,hr,hs,by omega,hd,hu⟩
  by_cases he : v<u
  · exact ⟨p,r,s,t,v,u,fp,fr,fs,ft,fv,fu,hl,hr,hs,ht,by omega,he⟩
  exact ⟨p,r,s,t,u,v,fp,fr,fs,ft,fu,fv,hl,hr,hs,ht,hu,by omega⟩

theorem Prior.span_double_six (h : Prior n) (hd : 0<d) (hn : d≤n) (ho : ¬2∣d)
    (hc : FiveOdd d) (hm : a d=modulus d) (hf : a (2*d)=modulus (2*d))
    (hh : a (d-1)^3<8*a (2*d)) : SpanSixOdd d := by
  obtain ⟨p,r,s,t,u,fp,fr,fs,ft,fu,hl,hr,hs,ht,hu⟩ := hc.ordered
  obtain ⟨x,hx⟩ := fp.corner_five fr fs ft fu hr hs ht hu
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have hx' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
      (hx ▸ hd : 0<p*(r*(s*(t*(u*x)))))))))
  by_cases he : SpanFive p r s t u x
  · exact False.elim (Nat.not_lt_of_ge (h.span_double_five fp.prime fr.prime fs.prime
      ft.prime fu.prime hx' hl hr hs ht hu he hx hn hm hf) hh)
  unfold SpanFive at he
  push Not at he
  obtain ⟨v,hv,h₁,hv',h₂,h₃,h₄,h₅⟩ := he
  have fv : Factor d v := ⟨hv,by rw [hx];exact Nat.dvd_mul_left_of_dvd hv' _⟩
  have := hv.large
  have : v≠2 := fun he=>ho (he ▸ fv.dvd)
  exact span_six_insert fp fr fs ft fu fv hl hr hs ht hu (by omega) h₁ h₂ h₃ h₄ h₅

theorem Peak.span_double_six (h : Peak 2 q d) (hd : 26≤d) (ho : ¬2∣d)
    (hs : (test 2 q d).oneSided (a (d-1)+2))
    (hf : (test 2 q d).fits (a (d-1)+2))
    (hh : a (d-1)<2*(slots 2 q d+1)) : SpanSixOdd d := by
  have hc : FiveOdd d := by
    rcases h.odd_window hd hs hf hh with h₁|⟨_,_,_,_,_,_,he,_⟩
    · exact h₁
    omega
  have hq := h.pair.right.large
  obtain ⟨hm,h₁,_⟩ := h.step_resets (by omega) (by omega) hs hf
  exact h.before.span_double_six (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    ho hc hm h₁ (h.binary_odd_high hd hs hf hh).2

theorem Peak.span_double_descent (h : Peak 2 q d) (hd : 26≤d) (ho : ¬2∣d)
    (hc : ¬Nat.Prime d) (hs : (test 2 q d).oneSided (a (d-1)+2))
    (hh : a (d-1)<2*(slots 2 q d+1)) (hj : ¬SpanSixOdd d) :
    FailedComposite 2 q d ∧ Earlier (2*q*d) :=
  h.test_descent hd hc fun hf=>hj (h.span_double_six hd ho hs hf hh)

end A211384Rounding
#print axioms A211384Rounding.span_six_insert
#print axioms A211384Rounding.Prior.span_double_six
#print axioms A211384Rounding.Peak.span_double_six
#print axioms A211384Rounding.Peak.span_double_descent
