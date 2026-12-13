import A211384ABCPellSizes

/-!
# The height cost of a Chebyshev factor

Removing the common factor reduces the logarithmic cost to
just over two powers of P, including the full factor Q.
-/

namespace A211384ABC

theorem pell_base_sizes {c P Q U : ℤ} {m : ℕ}
    (hc : 2≤c) (hm : 3≤m) (hp : (100*c)^(100*m)<P)
    (hq : Q≤c^(m-1)) (hpos : 0<Q) (hu : 0<U) (hu' : U≤P^2) :
    (4*c*Q*U)^10 ≤ P^21 := by
  have hc₀ : 0<c := by omega
  have h₀ : 4*c*Q ≤ (100*c)^m := by
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [pow_succ']
    exact mul_le_mul (by omega) (hq.trans (pow_le_pow_left₀ hc₀.le (by omega) _))
      hpos.le (by positivity)
  have h₁ : (4*c*Q)^10 ≤ P := by
    apply (pow_le_pow_left₀ (by positivity) h₀ 10).trans
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by omega) (by omega)).trans hp.le
  apply (pow_le_pow_left₀ (by positivity : 0 ≤ 4*c*Q*U)
    (mul_le_mul_of_nonneg_left hu' (by positivity)) 10).trans
  rw [mul_pow,← pow_mul P,show 21=1+2*10 by decide,pow_add,pow_one]
  exact mul_le_mul_of_nonneg_right h₁ (by rw [pow_mul]; positivity)

theorem pell_base_sizes_hundred {c P Q U : ℤ} {m : ℕ}
    (hc : 2≤c) (hm : 3≤m) (hp : (100*c)^(100*m)<P)
    (hq : Q≤c^(m-1)) (hpos : 0<Q) (hu : 0<U) (hu' : U≤P^2) :
    (4*c*Q*U)^100 ≤ P^201 := by
  have hc₀ : 0<c := by omega
  have h₀ : 4*c*Q ≤ (100*c)^m := by
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [pow_succ']
    exact mul_le_mul (by omega) (hq.trans (pow_le_pow_left₀ hc₀.le (by omega) _))
      hpos.le (by positivity)
  have h₁ : (4*c*Q)^100 ≤ P := by
    apply (pow_le_pow_left₀ (by positivity) h₀ 100).trans
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by omega) (by omega)).trans hp.le
  apply (pow_le_pow_left₀ (by positivity : 0 ≤ 4*c*Q*U)
    (mul_le_mul_of_nonneg_left hu' (by positivity)) 100).trans
  rw [mul_pow,← pow_mul P,show 201=1+2*100 by decide,pow_add,pow_one]
  exact mul_le_mul_of_nonneg_right h₁ (by rw [pow_mul]; positivity)

end A211384ABC

#print axioms A211384ABC.pell_base_sizes_hundred
