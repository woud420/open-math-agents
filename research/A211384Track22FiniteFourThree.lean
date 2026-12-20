import A211384Track22FiniteFourPair

/-!
# The case of a third and the exceptional set of primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.four_three (h : Prior n) (hn : 2*x≤n) (hi : x=3*i) (hj : x=r*j)
    (hk : x=s*k) (hm : x=t*m) (hr : IsPrime r) (hs : IsPrime s)
    (ha : 5≤r) (hb : r<s) (hc : s<t) (hd : s=7 → 23≤t)
    (hw : 5≤j) (hu : 0<k) (hy : 0<m) :
    a x*(a (4*i)*a (4*j)*a (4*k)*a (4*m)) ≤ a (2*x-1)^3*(a i*a j) := by
  have hl := Nat.mul_le_mul_right j ha
  have hf : a x*a (4*i)≤a (2*x-1)*a (2*x-1) :=
    Nat.mul_le_mul (term_mono (by omega)) (term_mono (by omega))
  rw [Nat.pow_succ,Nat.pow_two]
  by_cases he : 11≤s
  · have h₁ := h.four_pair hn hj hk hr ha he hb hw hu
    have h₂ := Nat.mul_le_mul_right m (by omega : 12≤t)
    have h₃ := term_mono (by omega : 4*m≤ i)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
      (Nat.mul_le_mul hf (Nat.mul_le_mul h₁ h₃)) (Nat.le_of_eq (by ac_rfl)))
  have hs' : s=7 := by have := lane_small_prime hs (by omega);omega
  have hr' : r=5 := by have := lane_small_prime hr (by omega);omega
  have h₁ := Nat.mul_le_mul_right m (hd hs')
  have h₂ := term_mono (by rw [hr'] at hj;omega : 4*m≤j)
  subst r s
  have h₃ := h.product (by decide : 0<2) (by decide : 0<3)
    (by omega : 1<2*k) (.inr (by decide)) (by omega)
  have h₄ := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 4*k≤2*(2*k)))
    (term_mono (by omega : 4*j≤3*(2*k)))) (Nat.le_trans h₃
      (Nat.mul_le_mul (term_mono (by omega : 2*(3*(2*k))≤2*x-1)) (term_mono (by omega : 2*k≤ i))))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
    (Nat.mul_le_mul hf (Nat.mul_le_mul h₄ h₂)) (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.four_three
