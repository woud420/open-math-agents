import A211384Track22FiniteSpanEvenEnd

/-!
# The remaining supports with exactly five odd primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanEvenCorner (d : Nat) := ∃ p r s t u x,
    Factor d p ∧ Factor d r ∧ Factor d s ∧ Factor d t ∧ Factor d u ∧
    3≤p ∧ p<r ∧ r<s ∧ s<t ∧ t<u ∧ p≤7 ∧
    (u<93 ∨ p=3 ∧ r=5 ∧ s=7 ∧ t≤19) ∧
    d=2*x ∧ SpanEvenCover p r s t u x

theorem Prior.span_even_corner (h : Prior n) (hd : 0<d) (hn : d≤n) (ho : 2∣d)
    (hc : FiveOdd d) (hm : a d=modulus d) (hf : a (2*d)=modulus (2*d))
    (hh : a (d-1)^3<8*a (2*d)) : SpanSixOdd d ∨ SpanEvenCorner d := by
  obtain ⟨p,r,s,t,u,fp,fr,fs,ft,fu,hl,hr,hs,ht,hu⟩ := hc.ordered
  obtain ⟨x,rfl⟩ := ho
  by_cases he : SpanEvenCover p r s t u x
  · obtain ⟨y,hy⟩ := (fp.odd_half hl).corner_five (fr.odd_half (by omega))
      (fs.odd_half (by omega)) (ft.odd_half (by omega)) (fu.odd_half (by omega))
      hr hs ht hu
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hy
    have hy' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
      (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
        (by omega : 0<p*(r*(s*(t*(u*y)))))))))
    have h₁ : p<11 := by
      by_contra! h₁
      exact Nat.not_lt_of_ge (h.span_even_five hn he fp.prime fr.prime fs.prime ft.prime
        fu.prime h₁ hr hs ht hu hy' hy hm hf) hh
    have h₂ := lane_small_prime fr.prime (by omega)
    have h₃ := lane_small_prime ft.prime (by omega)
    have h₄ := odd_prime_not_even fp.prime hl
    have h₅ : p≤7 := by
      by_cases h₆ : p≤3
      · omega
      have := lane_small_prime fp.prime (by omega)
      omega
    refine .inr ⟨p,r,s,t,u,x,fp,fr,fs,ft,fu,hl,hr,hs,ht,hu,h₅,?_,rfl,he⟩
    by_contra! h₆
    exact Nat.not_lt_of_ge (h.span_even_end hn he fp.prime fr.prime fs.prime ft.prime
      fu.prime hl hr hs ht hu hy' hy (by omega) (by intro h₇;omega) hm hf) hh
  unfold SpanEvenCover at he
  push Not at he
  obtain ⟨v,hv,hv',hv'',h₁,h₂,h₃,h₄,h₅⟩ := he
  have fv : Factor (2*x) v := ⟨hv,Nat.dvd_mul_left_of_dvd hv'' _⟩
  have := hv.large
  exact .inl (span_six_insert fp fr fs ft fu fv hl hr hs ht hu (by omega) h₁ h₂ h₃ h₄ h₅)

theorem Peak.span_even_corner (h : Peak 2 q d) (hd : 26≤d)
    (hs : (test 2 q d).oneSided (a (d-1)+2))
    (hf : (test 2 q d).fits (a (d-1)+2))
    (hh : a (d-1)<2*(slots 2 q d+1)) (hc : FiveOdd d) :
    SpanSixOdd d ∨ SpanEvenCorner d := by
  by_cases ho : 2∣d
  · have hq := h.pair.right.large
    obtain ⟨hm,h₁,_⟩ := h.step_resets (by omega) (by omega) hs hf
    exact h.before.span_even_corner (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      ho hc hm h₁ (h.binary_odd_high hd hs hf hh).2
  exact .inl (h.span_double_six hd ho hs hf hh)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_even_corner
#print axioms A211384Rounding.Peak.span_even_corner
