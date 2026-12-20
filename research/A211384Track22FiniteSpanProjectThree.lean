import A211384Track22FiniteSpanProjectDouble

/-!
# A dyadic interval contains at most three odd prime divisors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z i : Nat} {l e : Finset Nat}

theorem SpanDrop.three (h : SpanDrop q z (a (z-1))) (hq : 8*z≤q)
    (hl : SpanSheet z l) (he : a (2*z)=modulus (2*z)) :
    SpanWidth l 3 := by
  have ht : ∃ k, SpanWidth l k :=
    ⟨l.card,fun i _=>Finset.card_filter_le _ _⟩
  classical
  have hw := Nat.find_spec ht
  by_cases hk : Nat.find ht≤3
  · exact fun i hi=>Nat.le_trans (hw i hi) hk
  have hu := Nat.find_min ht (by omega : Nat.find ht-1<Nat.find ht)
  obtain ⟨e,hc,hc'⟩ := hl.packet h.2.1 hu
  have hm : 1<e.card := by omega
  obtain ⟨r,hr,s,hs,hh⟩ := Finset.one_lt_card.mp hm
  have := h.double hq hl he hw (by omega) hc hr hs hh
  omega

theorem span_project_sheet (hz : 27≤z) (hs : SmallFour z) : ∃ l, SpanSheet z l := by
  obtain ⟨l,_,hl⟩ := span_removals (p:=2) (by omega : 0<z)
  refine ⟨l.toFinset,fun i=>List.mem_toFinset.trans (hl i),?_⟩
  intro i hi
  obtain ⟨p,hp,hp',rfl⟩ := (hl i).mp (List.mem_toFinset.mp hi)
  have h₀ := hp.large
  have h₁ := Nat.mul_le_mul_right i (by omega : 3≤p)
  have hi' := Nat.pos_of_mul_pos_left (by omega : 0<p*i)
  obtain ⟨q,r,s,t,fq,fr,fs,ft,hq,hr,ht⟩ := hs
  have h₂ : ∃ u w, Factor i u ∧ Factor i w ∧ u<w := by
    by_cases h₃ : q=p
    · exact ⟨r,s,span_delete_factor hp fr (by omega),span_delete_factor hp fs (by omega),hr⟩
    have h₄ := span_delete_factor hp fq h₃
    by_cases h₅ : r=p
    · exact ⟨q,s,h₄,span_delete_factor hp fs (by omega),by omega⟩
    exact ⟨q,r,h₄,span_delete_factor hp fr h₅,hq⟩
  obtain ⟨u,w,fu,fw,hu⟩ := h₂
  have h₃ := fu.prime.large
  have h₄ := Nat.le_trans (Nat.mul_le_mul h₃ (by omega : 3≤w)) (Nat.le_of_dvd hi' (fu.pair fw hu))
  omega

theorem SpanDrop.near_three (h : SpanDrop q z (a (z-1))) (hq : 8*z≤q)
    (hs : SmallFour z) (he : a (2*z)=modulus (2*z)) (hr : SpanOddDiv z r)
    (hp : ∀ s∈e, SpanOddDiv z s ∧ s≠r ∧ s<2*r ∧ r<2*s) : e.card≤2 := by
  obtain ⟨l,hl⟩ := span_project_sheet h.2.1 hs
  exact Nat.le_of_lt_succ (h.neighbors hq hl he (h.three hq hl he) (by decide) hr hp)

end A211384Rounding
#print axioms A211384Rounding.SpanDrop.three
#print axioms A211384Rounding.span_project_sheet
#print axioms A211384Rounding.SpanDrop.near_three
