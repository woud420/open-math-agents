import A211384Track22FiniteTenthsLow

/-!
# Seven tenths at all odd indices with three prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tenths_odd (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r x)
    (hd : p*(q*(r*x))≤2*u) (he : 7*(p*(q*(r*x)))≤10*v) (hn : v<n)
    (hb : ThirdPay n (p*(q*(r*x))) b) (hl : 3≤p) :
    b*modulus (p*(q*(r*x)))≤a u*a v := by
  by_cases hh : p=3 ∧ q=5 ∧ r=7
  · obtain ⟨rfl,rfl,rfl⟩ := hh
    have hv := small_mod_three hp hq hr hx hc
    have ha := h.product (by decide : 0<3) (by decide : 0<4) (by omega : 1<6*x)
      (.inl (by decide)) (by omega)
    have hs := Nat.le_trans (Nat.mul_le_mul
      (term_mono (by omega : 3*(5*x)≤3*(6*x))) (term_mono (by omega : 3*(7*x)≤4*(6*x))))
      (Nat.le_trans ha (Nat.mul_le_mul (term_mono (by omega : 3*(4*(6*x))≤v))
        (term_mono (by omega : 6*x≤7*x))))
    have hh' := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 3≤2*(5*x))
      (by omega : 5≤2*(5*x))) (by omega : 7*x≤2*(5*x))
    have ht := hb.1.1 (5*x) (by rw [Nat.pow_succ,Nat.pow_two];omega) (by omega)
    rw [Nat.mul_comm b]
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<7*x))
    rw [Nat.mul_assoc (a (5*(7*x)))] at hv
    rw [Nat.mul_assoc (a u)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht))
      (Nat.le_trans hv (Nat.mul_le_mul (term_mono (by omega)) hs))
  have hm : modulus (p*(q*(r*x)))*a (r*x)≤a u*a v := by
    by_cases ha : p=3
    · have hp' := hp.large
      have hz := Nat.mul_le_mul_right (q*(r*x)) hl
      have ht := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)
      obtain ⟨k,hk,ha,hb⟩ := tenths_odd_fit hq hr (by omega) hj (by omega)
      have hv := Nat.mul_le_mul_right x ha
      rw [Nat.mul_assoc,Nat.mul_assoc k] at hv
      have hw := Nat.mul_le_mul_right (q*x) hb
      rw [Nat.mul_assoc,Nat.mul_assoc 7,Nat.mul_left_comm r q] at hw
      subst p
      have hh := h.product (by omega : 0<3) hk ht (.inl (odd_prime_not_even hp hl)) (by omega)
      have hh' := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hv))
        (Nat.le_trans hh (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(k*(q*x))≤v))))
      apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q*x))
      rw [Nat.mul_right_comm (modulus _),Nat.mul_assoc (a u)]
      have hd' := small_mod_three hp hq hr hx hc
      rw [Nat.mul_assoc (a (q*(r*x)))] at hd'
      exact Nat.le_trans hd' (Nat.mul_le_mul (term_mono (by omega)) hh')
    have ho := odd_prime_not_even hp hl
    have ha := Nat.mul_le_mul_right (q*(r*x)) (by omega : 4≤p)
    exact h.tenths_high hp hq hr hx hi hj hc (by omega) he hn (by omega)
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
#print axioms A211384Rounding.Prior.tenths_odd
