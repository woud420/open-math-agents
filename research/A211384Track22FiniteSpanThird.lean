import A211384Track22FiniteSpanFar

/-!
# Removing the largest quotient using a factor of three
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_third (h : Prior n) (_hp : 3≤p) (hr : 0<r) (ho : ¬2∣r)
    (hx : 1<x) (hj : 0<k) (hp' : p≤3*k) (hk : 2*k≤p)
    (hd : p*(r*x)≤2*u) (hn : p*(r*x)<2*n) :
    Q p x*a (r*x)≤Q 3 (k*x)*a u := by
  have hu := Nat.mul_le_mul_right (r*x) hk
  rw [Nat.mul_assoc] at hu
  have ht := h.product hj hr hx (.inr ho) (by omega)
  have ha := Nat.le_trans ht (Nat.mul_le_mul_right _ (term_mono (by omega : k*(r*x)≤u)))
  have hb := term_mono (Nat.mul_le_mul_right x hp')
  rw [←quot p x,Nat.mul_assoc 3,←quot 3 (k*x)] at hb
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [Nat.mul_right_comm (Q p x),Nat.mul_assoc (Q 3 _)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hb)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ha

theorem Prior.span_three_steps (h : Prior n) (hp : IsPrime p)
    (hr : 1<r) (hs : 1<s) (ht : 0<t) (hx : 0<x) (hl : 3≤p)
    {j : Nat} (hj : 0<j) (hk : 0<k) (hm : 0<m)
    (h₁ : p*s≤k*t) (h₂ : p*k*r≤m*j*s) (h₃ : 18*(m*j)≤5*(p*r))
    (he : 5*(p*(r*(s*(t*x))))≤6*v) (hn : v<n) :
    Q 3 (j*(s*(t*x)))*Q p (r*(t*x))*Q p (r*(s*x))*a (r*(s*x))≤a v := by
  have hy := Nat.mul_pos ht hx
  have hv := Nat.lt_of_lt_of_le hr (Nat.le_mul_of_pos_right _ hy)
  have hw := Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ hy)
  have h₄ : p*(r*(s*x))≤k*(r*(t*x)) := by
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : p*(r*(s*x))=p*s*(r*x)))
      (Nat.le_trans (Nat.mul_le_mul_right _ h₁) (Nat.le_of_eq (by ac_rfl)))
  have h₅ : p*(k*(r*(t*x)))≤m*(j*(s*(t*x))) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t*x) h₂
  have h₆ := Nat.mul_le_mul_right (s*(t*x)) h₃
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

end A211384Rounding
#print axioms A211384Rounding.Prior.span_third
#print axioms A211384Rounding.Prior.span_three_steps
