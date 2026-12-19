import A211384Track22FiniteThirdEven

/-!
# Three distinct prime factors at the shorter endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.third_even (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : 2<q) (hj : q<r) (hc : ThreePrimesOnly 2 q r x)
    (hd : 2*(q*(r*x))≤3*u) (he : 2*(q*(r*x))≤2*v) (hn : u<n)
    (hb : ThirdPay n (2*(q*(r*x))) b) (hl : (q≠3 ∨ r≠5) ∧ (q≠5 ∨ r≠7)) :
    b*modulus (2*(q*(r*x)))≤a u*a v := by
  have hm := small_mod_three twoPrime hq hr hx hc
  rcases third_twin hx hi hj hd he hn hb hm with hw|hw
  · have ht := h.third_even_cost hq hr hx hi hj hd hn hl
    rw [Nat.mul_comm b]
    apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<r) hx))
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw))
    rw [Nat.mul_assoc (a (q*(r*x)))] at hm
    rw [Nat.mul_comm (a u),Nat.mul_assoc (a v)]
    exact Nat.le_trans hm (Nat.mul_le_mul (term_mono (by omega)) ht)
  exact hw

theorem third_odd_fit (hq : IsPrime q) (hr : IsPrime r) (hi : p<q) (hj : q<r)
    (hp : p=3 ∨ p=5) : ∃ k, 0<k ∧ p*r≤k*q ∧ 6*k≤5*r := by
  rcases hp with rfl|rfl
  · obtain ⟨k,hk,_,ha,hb⟩ := small_odd_fit (.inr rfl) hq hr hi hj (.inl (by decide))
    exact ⟨k,hk,ha,hb⟩
  have hh := lane_small_prime hq (by omega)
  have hl := lane_small_prime hr (by omega)
  obtain ⟨k,hk,ha,hb⟩ := ceil_mul (by omega : 0<q) (by omega : 0<5*r)
  have ht := Nat.mul_le_mul_left r (by omega : 7≤q)
  have hu := Nat.mul_le_mul_right q (by omega : 11≤r)
  rw [Nat.mul_comm r 7] at ht
  refine ⟨k,hk,ha,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<q)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem Prior.third_all_odd (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r x)
    (hd : p*(q*(r*x))≤3*u) (he : 5*(p*(q*(r*x)))≤6*v) (hn : v<n)
    (hb : ThirdPay n (p*(q*(r*x))) b) (hl : 3≤p) :
    b*modulus (p*(q*(r*x)))≤a u*a v := by
  have hm : modulus (p*(q*(r*x)))*a (r*x)≤a u*a v := by
    by_cases ha : p=3 ∨ p=5
    · have hp' := hp.large
      have hz := Nat.mul_le_mul_right (q*(r*x)) hl
      have ht := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)
      obtain ⟨k,hk,ha,hb⟩ := third_odd_fit hq hr hi hj ha
      have hv := Nat.mul_le_mul_right x ha
      rw [Nat.mul_assoc,Nat.mul_assoc k] at hv
      have hw := Nat.mul_le_mul_right (q*x) hb
      rw [Nat.mul_assoc,Nat.mul_assoc 5,Nat.mul_left_comm r q] at hw
      have hu := Nat.mul_le_mul_left p hw
      rw [Nat.mul_left_comm p 6,Nat.mul_left_comm p 5] at hu
      have hh := h.product (by omega : 0<p) hk ht (.inl (odd_prime_not_even hp hl)) (by omega)
      have hh' := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hv))
        (Nat.le_trans hh (Nat.mul_le_mul_right _ (term_mono (by omega : p*(k*(q*x))≤v))))
      apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q*x))
      rw [Nat.mul_right_comm (modulus _),Nat.mul_assoc (a u)]
      have hd' := small_mod_three hp hq hr hx hc
      rw [Nat.mul_assoc (a (q*(r*x)))] at hd'
      exact Nat.le_trans hd' (Nat.mul_le_mul (term_mono (by omega)) hh')
    have ho := odd_prime_not_even hp hl
    have ha := Nat.mul_le_mul_right (q*(r*x)) (by omega : 6≤p)
    exact h.small_mod_high hp hq hr hx hi hj hc (by omega) he hn (by omega)
  have hu := Nat.le_mul_of_pos_right r hx
  have hv := Nat.mul_le_mul (by omega : p≤r*x)
    (Nat.mul_le_mul_right (r*x) (by omega : q≤r*x))
  rw [←Nat.mul_assoc (r*x)] at hv
  have hy := Nat.mul_le_mul_right (r*x) (Nat.mul_le_mul hp.large hq.large)
  rw [Nat.mul_assoc p] at hy
  rw [Nat.mul_comm b]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (hb.1.1 (r*x) (by
    apply Nat.le_trans hv
    rw [←Nat.pow_two,←Nat.pow_succ]
    exact Nat.pow_le_pow_left (by omega) _) (by omega))) hm

end A211384Rounding
#print axioms A211384Rounding.Prior.third_even
#print axioms A211384Rounding.third_odd_fit
#print axioms A211384Rounding.Prior.third_all_odd
