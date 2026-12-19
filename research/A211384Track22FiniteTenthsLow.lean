import A211384Track22FiniteTenthsHigh

/-!
# The even cases and odd shifts for seven tenths
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tenths_even (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : 2<q) (hj : q<r) (hc : ThreePrimesOnly 2 q r x)
    (hd : 2*(q*(r*x))≤2*u) (he : 7*(2*(q*(r*x)))≤10*v) (hn : v<n)
    (hb : ThirdPay n (2*(q*(r*x))) b) (hl : q≠3 ∨ r≠5) :
    b*modulus (2*(q*(r*x)))≤a u*a v := by
  by_cases hh : q=5 ∧ r=7
  · obtain ⟨rfl,rfl⟩ := hh
    have hm := small_mod_three twoPrime hq hr hx hc
    have hf := h.product (by decide : 0<3) (by decide : 0<4) (by omega : 1<4*x)
      (.inl (by decide)) (by omega)
    have ht := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*(5*x)≤3*(4*x)))
      (term_mono (by omega : 2*(7*x)≤4*(4*x))))
      (Nat.le_trans hf (Nat.mul_le_mul (term_mono (by omega : 3*(4*(4*x))≤v))
        (term_mono (by omega : 4*x≤7*x))))
    have hf' := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2≤2*(5*x))
      (by omega : 5≤2*(5*x))) (by omega : 7*x≤2*(5*x))
    have ha := hb.1.1 (5*x) (by rw [Nat.pow_succ,Nat.pow_two];omega) (by omega)
    rw [Nat.mul_comm b]
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<7*x))
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))
    rw [Nat.mul_assoc (a (5*(7*x)))] at hm
    rw [Nat.mul_assoc (a u)]
    exact Nat.le_trans hm (Nat.mul_le_mul (term_mono (by omega)) ht)
  rw [Nat.mul_comm (a u)]
  exact h.third_even hq hr hx hi hj hc (by omega) hd hn hb (by omega)

theorem tenths_odd_fit (hq : IsPrime q) (hr : IsPrime r) (hi : 3<q) (hj : q<r)
    (hl : q≠5 ∨ r≠7) : ∃ k, 0<k ∧ 3*r≤k*q ∧ 10*k≤7*r := by
  have hh := lane_small_prime hq hi
  have ht := lane_small_prime hr (by omega)
  obtain ⟨k,hk,ha,hb⟩ := ceil_mul (by omega : 0<q) (by omega : 0<3*r)
  by_cases he : q=5
  · subst q
    refine ⟨k,hk,ha,?_⟩
    omega
  have hu := Nat.mul_le_mul_right r (by omega : 7≤q)
  have hv := Nat.mul_le_mul_right q (by omega : 11≤r)
  rw [Nat.mul_comm q r] at hu
  refine ⟨k,hk,ha,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<q)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.tenths_even
#print axioms A211384Rounding.tenths_odd_fit
