import A211384Track22FiniteSpanGridDense

/-!
# Diverging numbers of nearby odd divisors beyond any given scale
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat}

theorem Peak.span_grid_dense (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) (ht : 3≤t)
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1))
    (hq : 24*(6^((16*n+2)*(16*n+3))*t)^4≤q) :
    ∃ r, t^2<r ∧ SpanNeighbors z r n :=
  h.span_grid_many hz hs hf hh ht (by decide : 0<2) (by omega : 2≤16*n+2)
    (span_dense_pairs n) hd hq

theorem SpanFall.cluster (h : SpanFall q z) (hs : SmallFour z)
    (he : a (2*z)=modulus (2*z)) (hq : 24*B^4≤q)
    (hr : SpanNeighbors z r k) (hk : 3≤k) (hb : r≤B^2) :
    ∃ e, SpanPacket z e ∧ k<e.card ∧ ∃ p∈e,B<p := by
  obtain ⟨l,hl⟩ := span_project_sheet h.2.1 hs
  have ht : ∃ m, 0<m ∧ SpanWidth l m :=
    ⟨l.card+1,by omega,fun i _=>Nat.le_trans (Finset.card_filter_le _ _) (by omega)⟩
  classical
  obtain ⟨hm,hw⟩ := Nat.find_spec ht
  have ha := h.local_bound (by rw [←Nat.pow_mul];exact hq : 24*(B^2)^2≤q)
    (hl.price h.2.1 hw he) hm
  obtain ⟨ho,e,he',hh⟩ := hr
  have hi := ha r hb ho e hh
  have hu := Nat.find_min ht (by omega : Nat.find ht-1<Nat.find ht)
  obtain ⟨g,hg,hg'⟩ := hl.packet h.2.1 (show ¬SpanWidth l (Nat.find ht-1) from
    fun hh=>hu ⟨by omega,hh⟩)
  refine ⟨g,hg,by omega,?_⟩
  by_contra! hh'
  obtain ⟨u,hu',v,hv,ho'⟩ := Finset.one_lt_card.mp (by omega : 1<g.card)
  have := ha.double hh' hg hu' hv ho'
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.span_grid_dense
#print axioms A211384Rounding.SpanFall.cluster
