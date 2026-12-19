import A211384Track22FiniteEndSmallPay

/-!
# Tighter interpolation for larger prime divisors
-/
namespace A211384Rounding

variable {p q r s x y n d f m u v w : Nat}

theorem Prior.small_mod_fit (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hc : ThreePrimesOnly p q r x)
    {k : Nat} (hk : 0<k) (ho : ¬2∣p ∨ ¬2∣k) (ha : p*r≤k*q)
    (hd : q*(r*x)≤u) (he : p*(k*(q*x))≤v) (hn : v<n) :
    modulus (p*(q*(r*x)))*a (r*x)≤a u*a v := by
  have hp' := hp.large
  have ht := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)
  have hm := Nat.mul_le_mul_right x ha
  rw [Nat.mul_assoc,Nat.mul_assoc k] at hm
  have hh := h.product (by omega : 0<p) hk ht ho (by omega)
  have hh' := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hm))
    (Nat.le_trans hh (Nat.mul_le_mul_right _ (term_mono he)))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q*x))
  rw [Nat.mul_right_comm (modulus _),Nat.mul_assoc (a u)]
  have hd' := small_mod_three hp hq hr hx hc
  rw [Nat.mul_assoc (a (q*(r*x)))] at hd'
  exact Nat.le_trans hd' (Nat.mul_le_mul (term_mono hd) hh')


theorem small_wide_fit (hp : p=2 ∨ p=3) (hq : IsPrime q) (hr : IsPrime r)
    (hq₁ : 11≤q) (hj : q<r) :
    ∃ k, 0<k ∧ ¬2∣k ∧ p*r≤k*q ∧ 12*k≤5*r := by
  have hq' := odd_prime_not_even hq (by omega)
  have hr' := odd_prime_not_even hr (by omega)
  by_cases he : r=13
  · have : q=11 := by omega
    subst q r
    rcases hp with rfl|rfl
    · exact ⟨3,by decide⟩
    exact ⟨5,by decide⟩
  obtain ⟨k,hk,ho,ha,hb⟩ := interp_odd_near (by omega : 0<q)
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<r))
  have hh := Nat.mul_le_mul_right r hq₁
  have hv := Nat.mul_le_mul_right q (by omega : 15≤r)
  rw [Nat.mul_comm r q] at hv
  have hu := Nat.mul_le_mul_right r (by omega : p≤3)
  refine ⟨k,hk,ho,ha,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<q)
  rw [Nat.mul_assoc,Nat.mul_assoc 5,Nat.mul_comm r q]
  omega

theorem small_middle_fit (hp : p=5 ∨ p=7) (hq : IsPrime q) (hr : IsPrime r)
    (hi : p<q) (hj : q<r) :
    ∃ k, 0<k ∧ p*r≤k*q ∧ 6*k≤5*r := by
  have hq' := odd_prime_not_even hq (by omega)
  have hr' := odd_prime_not_even hr (by omega)
  have hn : q≠9 := by intro h9;subst q;have := hq.factors 3 ⟨3,rfl⟩;omega
  have hn' : r≠9 := by intro h9;subst r;have := hr.factors 3 ⟨3,rfl⟩;omega
  obtain ⟨k,hk,ha,hb⟩ := ceil_mul (by omega : 0<q)
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<r))
  have hh := Nat.mul_le_mul_right r (by omega : 7*p≤5*q)
  rw [Nat.mul_assoc,Nat.mul_assoc 5] at hh
  have hv := Nat.mul_le_mul_right q (by omega : 11≤r)
  rw [Nat.mul_comm r q] at hv
  refine ⟨k,hk,ha,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<q)
  rw [Nat.mul_assoc,Nat.mul_assoc 5,Nat.mul_comm r q]
  omega

theorem small_fit_scale {k c : Nat} (hk : c*k≤5*r) :
    c*(p*(k*(q*x)))≤5*(p*(q*(r*x))) := by
  have hw := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (q*x) hk)
  rw [Nat.mul_assoc c,Nat.mul_assoc 5,Nat.mul_left_comm p c,Nat.mul_left_comm p 5,
    Nat.mul_left_comm r q] at hw
  exact hw

end A211384Rounding
#print axioms A211384Rounding.Prior.small_mod_fit
#print axioms A211384Rounding.small_wide_fit
#print axioms A211384Rounding.small_middle_fit
#print axioms A211384Rounding.small_fit_scale
