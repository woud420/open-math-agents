import A211384Track22FiniteSpanWindowPreTriple

/-!
# A lower bound for each of the two-prime deletions
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_delete_factor (hq : IsPrime q) (hp : Factor (q*y) p) (he : p≠q) :
    Factor y p :=
  ⟨hp.prime,(hp.coprime ⟨hq,Nat.dvd_mul_right ..⟩ he).dvd_of_dvd_mul_left hp.dvd⟩

theorem FiveOdd.span_delete (h : FiveOdd (p*y)) (hp : IsPrime p) :
    ∃ r s t u, Factor y r ∧ Factor y s ∧ Factor y t ∧ Factor y u ∧
      2<r ∧ r<s ∧ s<t ∧ t<u := by
  obtain ⟨r,s,t,u,q,fr,fs,ft,fu,fq,hl,hr,hs,ht,hu⟩ := h.ordered
  by_cases h₁ : r=p
  · exact ⟨s,t,u,q,span_delete_factor hp fs (by omega),span_delete_factor hp ft (by omega),
      span_delete_factor hp fu (by omega),span_delete_factor hp fq (by omega),by omega,hs,ht,hu⟩
  have h₂ := span_delete_factor hp fr h₁
  by_cases h₃ : s=p
  · exact ⟨r,t,u,q,h₂,span_delete_factor hp ft (by omega),
      span_delete_factor hp fu (by omega),span_delete_factor hp fq (by omega),hl,by omega,ht,hu⟩
  have h₄ := span_delete_factor hp fs h₃
  by_cases h₅ : t=p
  · exact ⟨r,s,u,q,h₂,h₄,span_delete_factor hp fu (by omega),
      span_delete_factor hp fq (by omega),hl,hr,by omega,hu⟩
  have h₆ := span_delete_factor hp ft h₅
  by_cases h₇ : u=p
  · exact ⟨r,s,t,q,h₂,h₄,h₆,span_delete_factor hp fq (by omega),hl,hr,hs,by omega⟩
  exact ⟨r,s,t,u,h₂,h₄,h₆,span_delete_factor hp fu h₇,hl,hr,hs,ht⟩

theorem SpanNear.remove_lower {b i : Nat} (h : SpanNear x v b (p*y)) (hc : SpanHalf x v)
    (hv : 0<v) (hd : FiveOdd (p*y)) (hp : IsPrime p) (hi : Removed p y i) : 300≤ i := by
  obtain ⟨q,hq,_,rfl⟩ := hi
  have h₀ := h.1
  have h₀' : 0< i := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (by unfold SpanHalf at hc;omega : 0<p*(q*i)))
  obtain ⟨r,s,t,u,fr,fs,ft,fu,hl,hr,hs,ht⟩ := hd.span_delete hp
  obtain ⟨r',s',t',f,g,j,hl',hr',hs'⟩ :
      ∃ r s t, Factor i r ∧ Factor i s ∧ Factor i t ∧ 2<r ∧ r<s ∧ s<t := by
    by_cases h₁ : r=q
    · exact ⟨s,t,u,span_delete_factor hq fs (by omega),span_delete_factor hq ft (by omega),
        span_delete_factor hq fu (by omega),by omega,hs,ht⟩
    have h₂ := span_delete_factor hq fr h₁
    by_cases h₃ : s=q
    · exact ⟨r,t,u,h₂,span_delete_factor hq ft (by omega),span_delete_factor hq fu (by omega),
        hl,by omega,ht⟩
    have h₄ := span_delete_factor hq fs h₃
    by_cases h₅ : t=q
    · exact ⟨r,s,u,h₂,h₄,span_delete_factor hq fu (by omega),hl,hr,by omega⟩
    exact ⟨r,s,t,h₂,h₄,span_delete_factor hq ft h₅,hl,hr,hs⟩
  have h₁ := (h.odd hc hv ⟨f.prime,Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd f.dvd _) _⟩
    (by omega)).1
  have h₂ := Nat.mul_le_mul h₁ (Nat.mul_le_mul (by omega : 11≤s') (by omega : 11≤t'))
  exact Nat.le_trans (by decide : 300≤11*(11*11))
    (Nat.le_trans h₂ (Nat.le_of_dvd h₀' (f.triple g j hr' hs')))

end A211384Rounding
#print axioms A211384Rounding.span_delete_factor
#print axioms A211384Rounding.FiveOdd.span_delete
#print axioms A211384Rounding.SpanNear.remove_lower
