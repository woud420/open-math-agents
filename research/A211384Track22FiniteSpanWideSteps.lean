import A211384Track22FiniteSpanWide

/-!
# Three shortened shifts before the modulus index
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_wide_steps (h : Prior n) (hp : IsPrime p)
    (hr : 1<r) (hs : 1<s) (ht : 0<t) (hx : 0<x) (hl : 3≤p)
    {j : Nat} (hj : 0<j) (hk : 0<k) (hm : 0<m)
    (h₁ : p*s≤k*t) (h₂ : p*k*r≤m*j*s) (h₃ : 3*(m*j)<p*r)
    (he : p*(r*(s*(t*x)))≤v+1) (hn : v<n) :
    Q 3 (j*(s*(t*x)))*Q p (r*(t*x))*Q p (r*(s*x))*a (r*(s*x))≤a v := by
  have hy := Nat.mul_pos ht hx
  have hv := Nat.lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ hy)
  have hw := Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ hy)
  have h₄ : p*(r*(s*x))≤k*(r*(t*x)) := by
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : p*(r*(s*x))=p*s*(r*x)))
      (Nat.le_trans (Nat.mul_le_mul_right _ h₁) (Nat.le_of_eq (by ac_rfl)))
  have h₅ : p*(k*(r*(t*x)))≤m*(j*(s*(t*x))) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t*x) h₂
  have h₆ := Nat.mul_lt_mul_of_pos_right h₃ (by omega : 0<s*(t*x))
  simp only [Nat.mul_assoc] at h₆
  have h₇ := h.scale hp hv hk (.inl (by omega)) (by omega)
  have hz := Nat.le_mul_of_pos_left (s*(t*x)) hj
  have h₈ := h.scale threePrime (by omega : 1<j*(s*(t*x))) hm (.inl (by decide)) (by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc,quot]
  have hi := Nat.mul_le_mul h₇ (term_mono h₄)
  rw [quot] at hi
  have hi' := Nat.mul_le_mul h₈ (Nat.le_trans hi (term_mono h₅))
  rw [quot] at hi'
  exact Nat.le_trans hi' (term_mono (by omega))

theorem Prior.span_wide (h : Prior n) (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hi : p<r) (hj : r<s) (ht : s<t) (hl : 3≤p)
    (hc : SpanSupport p r s t x) (hd : p*(r*(s*(t*x)))≤2*u)
    (he : 5*(p*(r*(s*(t*x))))≤6*v) (hn : v<n)
    (hw : 5≤p) (hb : 4*(p-1)<r) (hh : p*(r*(s*(t*x)))≤v+1) :
    a (r*(s*x))*modulus (p*(r*(s*(t*x))))≤a u*a v := by
  have hy := Nat.mul_pos (by omega : 0<t) hx
  have hz := Nat.lt_of_lt_of_le hs.large (Nat.le_mul_of_pos_right _ hy)
  have hu := Nat.mul_pos (by omega : 0<r) (by omega : 0<s*(t*x))
  have ha := Nat.mul_le_mul_right (r*(s*(t*x))) hl
  obtain ⟨j,m,hj',ha',hb',hm,h₂,h₃⟩ := span_wide_fit hw hb hj
  have h₄ := h.span_wide_steps hp hr.large hs.large (by omega) hx hl hj' (by omega) hm
    (Nat.mul_le_mul_left p (Nat.le_of_lt ht)) h₂ h₃ hh hn
  have h₅ := h.span_third hl (by omega) (odd_prime_not_even hr (by omega)) hz
    hj' ha' hb' hd (by omega)
  have h₆ := span_delete hp hr.large hs.large (by omega) hx hc
  rw [←pitch hp.large hu]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₆))
  refine Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans (Nat.mul_le_mul_right
      (Q p (r*(t*x))*Q p (r*(s*x))*a (r*(s*x))) h₅) ?_)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left _ h₄)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_wide_steps
#print axioms A211384Rounding.Prior.span_wide
