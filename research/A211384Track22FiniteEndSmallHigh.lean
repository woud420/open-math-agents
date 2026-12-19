import A211384Track22FiniteEndSmallLow

/-!
# Paying for a doubled lower row when all three primes are at least five
-/
namespace A211384Rounding

variable {p q r x n u v : Nat}

theorem Prior.small_mod_high (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r x)
    (hd : 2*(q*(r*x))≤u) (he : 5*(p*(q*(r*x)))≤6*v) (hn : v<n) (hl : 5≤p) :
    modulus (p*(q*(r*x)))*a (r*x)≤a u*a v := by
  have ho := odd_prime_not_even hp (by omega)
  have hq' := odd_prime_not_even hq (by omega)
  have hr' := odd_prime_not_even hr (by omega)
  have ht := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)
  have hu := Nat.mul_le_mul_right (q*(r*x)) hl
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
  have h₈ := small_mod_three hp hq hr hx hc
  rw [Nat.mul_assoc (a (q*(r*x)))] at h₈
  have h₉ := Nat.le_trans h₈ (Nat.mul_le_mul_left _ h₅)
  rw [Nat.mul_left_comm _ (a v),Nat.mul_comm (a (q*(r*x)))] at h₉
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q*x))
  rw [Nat.mul_right_comm (modulus _)]
  exact Nat.le_trans h₉ (Nat.le_trans (Nat.mul_le_mul_left _ h₇) (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.small_mod_high
