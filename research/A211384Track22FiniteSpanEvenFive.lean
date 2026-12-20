import A211384Track22FiniteSpanEvenLarge

/-!
# The least prime of a five-prime odd support at a doubled base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_even_five (h : Prior n) (hn : 2*x≤n)
    (hc : SpanEvenCover p r s t u x)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t) (hu : IsPrime u)
    (hl : 11≤p) (ha : p<r) (hb : r<s) (hd : s<t) (hj : t<u)
    (hy : 0<y) (hx : x=p*(r*(s*(t*(u*y)))))
    (he : a (2*x)=modulus (2*x)) (hf : a (2*(2*x))=modulus (2*(2*x))) :
    8*a (2*(2*x))≤a (2*x-1)^3 := by
  let i := r*(s*(t*(u*y)))
  let j := p*(s*(t*(u*y)))
  let k := p*(r*(t*(u*y)))
  let m := p*(r*(s*(u*y)))
  let v := p*(r*(s*(t*y)))
  have ho := lane_small_prime hs (by omega)
  have ho' := lane_small_prime hr (by omega)
  have h₁ : x=p*i := hx
  have h₂ : x=r*j := by unfold j;rw [hx];ac_rfl
  have h₃ : x=s*k := by unfold k;rw [hx];ac_rfl
  have h₄ : x=t*m := by unfold m;rw [hx];ac_rfl
  have h₅ : x=u*v := by unfold v;rw [hx];ac_rfl
  have hv := Nat.mul_le_mul hl (Nat.mul_le_mul (by omega : 13≤r)
    (Nat.mul_le_mul (by omega : 17≤s) (Nat.mul_le_mul (by omega : 1≤t) hy)))
  have h₆ : 100≤v := by unfold v;omega
  have h₇ : 100≤m := Nat.le_trans h₆ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hj)))))
  have h₈ : 100≤k := Nat.le_trans h₇ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.le_of_lt hd))))
  have h₉ : 100≤j := Nat.le_trans h₈ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.le_of_lt hb)))
  have h₀ : 100≤ i := Nat.le_trans h₉ (Nat.mul_le_mul_right _ (Nat.le_of_lt ha))
  have hx' := Nat.mul_pos (by omega : 0<p) (by omega : 0< i)
  rw [←h₁] at hx'
  have ht₁ := h.span_even_third hn h₁ h₃ hl (by omega) (by omega) (by omega)
  have ht₂ := h.span_even_triple hn h₁ h₂ h₄ h₅ hp hr hs ht hu hl ha hb hd hj h₉ (by omega) h₆
  have ht₃ := hc.consecutive hp.large hr.large hs.large ht.large hu.large hx'
    h₁ h₂ h₃ h₄ h₅ he hf
  have ht₄ := Nat.mul_le_mul (term_mono (by omega : x≤2*x-1)) (Nat.mul_le_mul ht₁ ht₂)
  have ht₅ := Nat.le_trans (by have := above (by omega : 1<m);omega : 8≤a m)
    (Nat.le_mul_of_pos_right _ (positive (by omega : 0<v)))
  apply Nat.le_of_mul_le_mul_right _
    (Nat.mul_pos (Nat.mul_pos (positive (by omega : 0< i)) (positive (by omega : 0<j)))
      (positive (by omega : 0<k)))
  rw [Nat.pow_succ,Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht₅))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ht₃
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans ht₄ (Nat.le_of_eq (by ac_rfl))))))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_even_five
