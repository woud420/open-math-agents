import A211384Track22FiniteSpanArchDivisors
import A211384Track22FiniteSpanGridCrowd

/-!
# A forced packet twice the size of a small rescalable cluster
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B i j : Nat} {e l : Finset Nat}

theorem SpanFall.arch_packet (h : SpanFall q z) (hq : 24*B^4≤q)
    (hs₀ : SmallFour z) (he : a (2*z)=modulus (2*z))
    (hl : ∀ d∈e, SpanOddDiv z d ∧ SpanOddDiv z (t*d) ∧ t*d≤B^2 ∧ r≤d ∧ d≤s)
    (hr : r∈e) (hs : s∈e) (hrs : r<s) (ht : 0<t) (hw : 5*s≤7*r)
    (ha : SpanOddDiv z p) (hb : s≤2*p)
    (hj : 3*p*(t*s+r)≤2*r*(t*s)) :
    ∃ f, SpanPacket z f ∧ 2*e.card≤f.card ∧ ∃ d∈f,B<d := by
  have hq' : 24*(B^2)^2≤q := by rw [←Nat.pow_mul];exact hq
  have hh := h.arch_divisors hq' hl hr hs hrs ht hw ha hb hj
  obtain ⟨l,hl⟩ := span_project_sheet h.2.1 hs₀
  have hi : ∃ k, 0<k ∧ SpanWidth l k :=
    ⟨l.card+1,by omega,fun i _=>Nat.le_trans (Finset.card_filter_le _ _) (by omega)⟩
  classical
  obtain ⟨hk,hk'⟩ := Nat.find_spec hi
  have h₀ := h.price_room (hl.price h.2.1 hk' he) hk hh.le
  have h₁ : 1<e.card := Finset.one_lt_card.mpr ⟨r,hr,s,hs,by omega⟩
  have h₂ := Nat.find_min hi (by omega : Nat.find hi-1<Nat.find hi)
  obtain ⟨f,hf,hf'⟩ := hl.packet h.2.1 (show ¬SpanWidth l (Nat.find hi-1) from
    fun hh=>h₂ ⟨by omega,hh⟩)
  refine ⟨f,hf,by omega,?_⟩
  by_contra! h₃
  obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp (by omega : 1<f.card)
  have := (h.local_bound hq' (hl.price h.2.1 hk' he) hk).double h₃ hf hu hv hne
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanFall.arch_packet
