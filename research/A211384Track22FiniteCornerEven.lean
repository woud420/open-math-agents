import A211384Track22FiniteCornerSmall

/-!
# A direct grouping for even moduli with exactly four distinct primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.corner_even (h : Prior n) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hi : 2<r) (hj : r<s) (hk : s<t) (hx : 0<x)
    (hd : 2*(r*(s*(t*x)))≤420*y) (hn : 420*y<n) :
    a (2*(s*(t*x)))*a (2*(r*(t*x)))*a (2*(r*(s*x)))≤
      a (165*y)*a (105*y)*a (s*(t*x)) := by
  have h₁ := lane_small_prime hs (by omega)
  have h₂ := lane_small_prime ht (by omega)
  have h₃ := Nat.mul_le_mul_right (s*(t*x)) (by omega : 3≤r)
  have h₄ := Nat.mul_le_mul_right (r*(t*x)) (by omega : 5≤s)
  rw [Nat.mul_left_comm s r] at h₄
  have ha := Nat.mul_le_mul (term_mono (by omega : 2*(s*(t*x))≤165*y))
    (term_mono (by omega : 2*(r*(t*x))≤105*y))
  by_cases he : 2*r≤t
  · have hb := Nat.mul_le_mul_right (s*x) he
    rw [Nat.mul_assoc,Nat.mul_left_comm t s] at hb
    exact Nat.mul_le_mul ha (term_mono hb)
  have h₅ := lane_small_prime hr (by omega : 3<r)
  have hu := Nat.mul_le_mul (by omega : 2≤s) (Nat.mul_le_mul (by omega : 1≤t) hx)
  by_cases hl : r=7
  · subst r
    have h₆ := Nat.mul_le_mul_right (t*x) (by omega : 11≤s)
    have h₇ := Nat.mul_le_mul_right x (by omega : 13≤t)
    have h₈ := Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right x (Nat.le_of_lt hk))
    have h₉ := h.product (by decide : 0<2) (by decide : 0<3)
      (by omega : 1<7*(t*x)) (.inr (by decide)) (by omega)
    have hu' := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*(7*(t*x))≤2*(7*(t*x))))
      (term_mono (by omega : 2*(7*(s*x))≤3*(7*(t*x))))) (Nat.le_trans h₉
        (Nat.mul_le_mul (term_mono (by omega : 2*(3*(7*(t*x)))≤165*y))
          (term_mono (by omega : 7*(t*x)≤s*(t*x)))))
    have hv := Nat.mul_le_mul (term_mono (by omega : 2*(s*(t*x))≤105*y)) hu'
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hv (Nat.le_of_eq (by ac_rfl)))
  have h₆ := Nat.mul_le_mul_right (s*(t*x)) (by omega : 11≤r)
  have h₇ := Nat.mul_le_mul_right (t*x) (by omega : 2*r≤2*s)
  have h₈ := Nat.mul_le_mul_right (s*x) (by omega : 2*r≤3*t)
  rw [Nat.mul_assoc,Nat.mul_assoc 2] at h₇
  rw [Nat.mul_assoc,Nat.mul_assoc 3,Nat.mul_left_comm t s] at h₈
  have h₉ := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<s*(t*x)) (.inr (by decide)) (by omega)
  have hh := Nat.le_trans (Nat.mul_le_mul (term_mono h₇) (term_mono h₈))
    (Nat.le_trans h₉ (Nat.mul_le_mul_right _ (term_mono (by omega : 2*(3*(s*(t*x)))≤165*y))))
  have hv := Nat.mul_le_mul (term_mono (by omega : 2*(s*(t*x))≤105*y)) hh
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hv (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.corner_even
