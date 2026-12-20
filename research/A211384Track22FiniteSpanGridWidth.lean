import A211384Track22FiniteSpanGridThin

/-!
# Bound the neighbor count by three plus twice the tail contribution
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {l : Finset Nat}

theorem span_sheet_ceil (hc : 7≤y) (_hk : 0<k) (hr : 0<t)
    (ha : x^t*7^m≤y^m) (hm : m≤k*t) :
    x*7^k≤y^k := by
  have h₀ : x^t*7^(k*t) ≤ y^(k*t) := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hm
    rw [hs,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul ha (Nat.pow_le_pow_left hc _)
  rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow] at h₀
  exact Nat.le_of_not_lt fun he=>Nat.not_lt_of_ge h₀ (Nat.pow_lt_pow_left he hr.ne')

theorem SpanSheet.split_bound (h : SpanSheet z l) (hz : 27≤z)
    (hn : z≤n) (hp : Prior n) (ht : 5^t≤B)
    (he : a (2*z)=modulus (2*z))
    (hl : SpanWidth (spanNear z B l) k) (ht' : 0<t)
    (hk : 0<m) (hm : (spanFar z B l).card≤m*t) :
    Q 2 z*7^(k+m)≤a (z-1)^(k+m) := by
  have hi := span_sheet_ceil (Nat.le_trans (by decide : 7≤a 6)
    (term_mono (by omega : 6≤z-1))) hk ht' (h.far_bound hz hn hp ht) hm
  have hh := h.quot hz he
  have hd : (∏ i∈spanNear z B l,Q 2 i)*(∏ i∈spanFar z B l,Q 2 i)=∏ i∈l,Q 2 i :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  rw [←hd] at hh
  rw [Nat.pow_add,Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hh)
  rw [Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (h.near_bound hz hl) hi

theorem SpanFall.split_local (h : SpanFall q z)
    (hq : 24*B^4≤q) (hl : SpanSheet z l) (ht : 5^t≤B)
    (he : a (2*z)=modulus (2*z)) (ht' : 0<t)
    (hk : 0<m) (hm : (spanFar z B l).card≤m*t) :
    SpanLocal z (B^2) (2*m+3) := by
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
  intro p hp hr e he'
  have := h₁ p hp hr e he'
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanSheet.split_bound
#print axioms A211384Rounding.SpanFall.split_local
