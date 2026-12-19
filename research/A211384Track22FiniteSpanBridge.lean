import A211384Track22FiniteSpanDelete

/-!
# Charging the two largest odd deletions to the two endpoints
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_bridge (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : p<q) (hj : q<r) (hl : 3≤p)
    (hd : p*(q*(r*x))≤2*u) (he : 5*(p*(q*(r*x)))≤6*v) (hn : v<n) :
    a (q*(r*x))*a (p*(q*x))*a (p*(r*x))≤a u*a v*a (q*x) := by
  by_cases hm : p=3
  · have hp' := hp.large
    have ht := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)
    have hy := Nat.mul_pos (by omega : 0<r) hx
    have hu := Nat.mul_le_mul_right (q*(r*x)) hp'
    obtain ⟨k,hk,ho,ha,hb⟩ := small_odd_fit (.inr hm) hq hr hi hj (.inl (by omega))
    have hm := Nat.mul_le_mul_right x ha
    rw [Nat.mul_assoc,Nat.mul_assoc k] at hm
    have hw := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (q*x) hb)
    rw [Nat.mul_assoc 6,Nat.mul_assoc 5,Nat.mul_left_comm p 6,Nat.mul_left_comm p 5,
      Nat.mul_left_comm r q] at hw
    have hh := h.product (by omega : 0<p) hk ht (.inr ho) (by omega)
    have hh' := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hm))
      (Nat.le_trans hh (Nat.mul_le_mul_right _ (term_mono (by omega : p*(k*(q*x))≤v))))
    rw [Nat.mul_assoc,Nat.mul_assoc (a u)]
    exact Nat.mul_le_mul (term_mono (by omega)) hh'
  have ho := odd_prime_not_even hp (by omega)
  have hl : 5≤p := by omega
  have hd' := Nat.mul_le_mul_right (q*(r*x)) hl
  have hd : 2*(q*(r*x))≤u := by omega
  have hq' := odd_prime_not_even hq (by omega)
  have hr' := odd_prime_not_even hr (by omega)
  have ht := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)
  obtain ⟨j,k,hj',hk,hj₁,ha,hb,hw⟩ := small_even_fit hl ho hq' hi hj
  have h₁ := Nat.mul_le_mul_right (q*x) ha
  rw [Nat.mul_comm 2 j,Nat.mul_assoc] at h₁
  have h₂ := Nat.mul_le_mul_right x hb
  rw [Nat.mul_assoc,Nat.mul_assoc k,Nat.mul_assoc 2] at h₂
  have h₃ := Nat.mul_le_mul_right (q*x) hw
  rw [Nat.mul_assoc,Nat.mul_assoc j,Nat.mul_assoc 2,Nat.mul_left_comm 2 k,
    Nat.mul_assoc 5,Nat.mul_assoc p,Nat.mul_left_comm r q] at h₃
  have h₄ := h.product hj' hk (by omega : 1<2*(q*x)) (.inl hj₁) (by omega)
  have h₅ := Nat.le_trans (Nat.mul_le_mul (term_mono h₁) (term_mono h₂))
    (Nat.le_trans h₄ (Nat.mul_le_mul_right _
      (term_mono (by omega : j*(k*(2*(q*x)))≤v))))
  have h₆ := h.product (by decide : 0<2) (by omega : 0<r) ht (.inr hr')
    (by rw [Nat.mul_left_comm r q];omega)
  rw [Nat.mul_left_comm r q] at h₆
  have h₇ := Nat.le_trans h₆
    (Nat.mul_le_mul_right _ (term_mono hd))
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₅)
  rw [Nat.mul_left_comm _ (a v),Nat.mul_comm (a (q*(r*x)))]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₇) (Nat.le_of_eq (by ac_rfl))

theorem Prior.span_charge (h : Prior n) (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hi : p<r) (hj : r<s) (ht : 1<t) (hl : 3≤p)
    (hc : SpanSupport p r s t x) (hd : p*(r*(s*(t*x)))≤2*u)
    (he : 5*(p*(r*(s*(t*x))))≤6*v) (hn : v<n) :
    modulus (p*(r*(s*(t*x))))*a (s*(t*x))≤a u*a v*Q p (r*(s*x)) := by
  have hy := Nat.mul_pos (by omega : 0<t) hx
  have hz := h.span_bridge hp hr hs hy hi hj hl hd he hn
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<r) hy))
  rw [Nat.mul_right_comm (modulus _),Nat.mul_right_comm (a u*a v)]
  exact Nat.le_trans (span_four hp hr.large hs.large ht hx hc) (Nat.mul_le_mul_right _ hz)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_bridge
#print axioms A211384Rounding.Prior.span_charge
