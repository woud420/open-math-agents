import A211384Track22FiniteSpanOuterUniform

/-!
# Concatenating four deletion intervals
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_outer_steps (h : Prior n) (hp : IsPrime p)
    (hr : 1<r) (hs : 1<s) (ht : 0<t) (hu : 0<u) (hx : 0<x) (hl : 3≤p)
    {j l : Nat} (hl' : 0<l) (hj : 0<j) (hk : 0<k) (hm : 0<m)
    (h₀ : p*t≤k*u) (h₁ : p*k*s≤l*t) (h₂ : p*l*r≤m*j*s) (h₃ : 3*(m*j)<p*r)
    (he : p*(r*(s*(t*(u*x))))≤v+1) (hn : v<n) :
    Q 3 (j*(s*(t*(u*x))))*Q p (r*(t*(u*x)))*Q p (r*(s*(u*x)))*Q p (r*(s*(t*x)))*a (r*(s*(t*x)))≤a v := by
  have hy' := Nat.mul_pos hu hx
  have hy := Nat.mul_pos ht hy'
  have hv := Nat.lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ hy)
  have hw := Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ hy)
  have h₀' : p*(r*(s*(t*x)))≤k*(r*(s*(u*x))) := by
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : p*(r*(s*(t*x)))=p*t*(r*(s*x))))
      (Nat.le_trans (Nat.mul_le_mul_right _ h₀) (Nat.le_of_eq (by ac_rfl)))
  have h₄ : p*(k*(r*(s*(u*x))))≤l*(r*(t*(u*x))) := by
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : p*(k*(r*(s*(u*x))))=p*k*s*(r*(u*x))))
      (Nat.le_trans (Nat.mul_le_mul_right _ h₁) (Nat.le_of_eq (by ac_rfl)))
  have h₅ : p*(l*(r*(t*(u*x))))≤m*(j*(s*(t*(u*x)))) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t*(u*x)) h₂
  have h₆ := Nat.mul_lt_mul_of_pos_right h₃ (by omega : 0<s*(t*(u*x)))
  simp only [Nat.mul_assoc] at h₆
  have h₇ := h.scale hp hv hl' (.inl (by omega)) (by omega)
  have hz := Nat.le_mul_of_pos_left (s*(t*(u*x))) hj
  have h₈ := h.scale threePrime (by omega : 1<j*(s*(t*(u*x)))) hm (.inl (by decide)) (by omega)
  have hz' := Nat.lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega : 0<s) hy'))
  have h₉ := h.scale hp hz' hk (.inl (by omega)) (by
    have := Nat.le_mul_of_pos_left (l*(r*(t*(u*x)))) (by omega : 0<p);omega)
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,quot]
  have hi'' := Nat.mul_le_mul h₉ (term_mono h₀')
  rw [quot] at hi''
  have hi := Nat.mul_le_mul h₇ (Nat.le_trans hi'' (term_mono h₄))
  rw [quot] at hi
  have hi' := Nat.mul_le_mul h₈ (Nat.le_trans hi (term_mono h₅))
  rw [quot] at hi'
  exact Nat.le_trans hi' (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_outer_steps
