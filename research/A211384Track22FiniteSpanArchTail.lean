import A211384Track22FiniteSpanArchPacket
import A211384Track22FiniteSpanGridThinTail

/-!
# The number of large prime divisors demanded by a copied cluster
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B D i j : Nat} {e l : Finset Nat}

theorem SpanFall.arch_tail_price (h : SpanFall q z)
    (hq : 24*B^4≤q) (hl : SpanSheet z l) (ht : 5^t≤B)
    (he : a (2*z)=modulus (2*z)) (ht' : 0<t)
    (hk : 0<m) (hm : (spanFar z B l).card≤m*t) :
    ∃ j,0<j ∧ j≤2*m+3 ∧ Q 2 z*7^j≤a (z-1)^j := by
  have hz := h.2.1
  have hq' : 24*(B^2)^2≤q := by rw [←Nat.pow_mul];exact hq
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by decide : 0<2)
    (Nat.zero_lt_of_lt h.1.pair.right.large))
  have hd : ∃ k,SpanWidth (spanNear z B l) k :=
    ⟨(spanNear z B l).card,fun i _=>Finset.card_filter_le _ _⟩
  classical
  have hw := Nat.find_spec hd
  have h₁ := h.local_bound hq' (hl.split_bound hz hn h.1.before ht he hw ht' hk hm) (by omega)
  have h₂ : Nat.find hd≤m+3 := by
    by_contra! hu
    obtain ⟨e,hc,hc',hb⟩ := hl.small_packet (Nat.find_min hd (by omega :
      Nat.find hd-1<Nat.find hd))
    obtain ⟨r,hr,s,hs,hh⟩ := Finset.one_lt_card.mp (by omega : 1<e.card)
    have := h₁.double hb hc hr hs hh
    omega
  exact ⟨_,by omega,by omega,hl.split_bound hz hn h.1.before ht he hw ht' hk hm⟩

theorem SpanFall.arch_tail (h : SpanFall q z) (hq : 24*B^4≤q)
    (hs₀ : SmallFour z) (he : a (2*z)=modulus (2*z))
    (hl : ∀ d∈e, SpanOddDiv z d ∧ SpanOddDiv z (t*d) ∧ t*d≤B^2 ∧ r≤d ∧ d≤s)
    (hr : r∈e) (hs : s∈e) (hrs : r<s) (ht : 0<t) (hw : 5*s≤7*r)
    (ha : SpanOddDiv z p) (hb : s≤2*p)
    (hj : 3*p*(t*s+r)≤2*r*(t*s))
    (hd : 5^D≤B) (hd' : 0<D) (hc : 3≤e.card) :
    (e.card-2)*D<(spanTailSet z B).card := by
  obtain ⟨l,hl'⟩ := span_project_sheet h.2.1 hs₀
  apply Nat.lt_of_not_ge
  intro h₀
  obtain ⟨j,hj',hl'',hp⟩ := h.arch_tail_price hq hl' hd he hd' (by omega : 0<e.card-2)
    (Nat.le_trans (hl'.tail (by have := h.2.1;omega) _) h₀)
  have h₁ := h.arch_divisors (by rw [←Nat.pow_mul];exact hq : 24*(B^2)^2≤q)
    hl hr hs hrs ht hw ha hb hj
  have := h.price_room hp hj' h₁.le
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanFall.arch_tail_price
#print axioms A211384Rounding.SpanFall.arch_tail
