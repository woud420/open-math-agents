import A211384Track22FiniteSpanRiseLCM

/-!
# Either many small prime factors or a large residual at one of them
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem span_rise_constant (hk : 0<k) : 14*12^k≤13^(2*k) := by
  have hh := Nat.le_self_pow (by omega : k≠0) 14
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hh)
    (by rw [←Nat.mul_pow];exact Nat.pow_le_pow_left (by decide) _)

theorem span_rise_residual_bound (hq : 0<q) (hk : 0<k) (hz : 196≤z)
    (hc : (rungFront q z 1).card≤2*k)
    (hm : ∀ r∈rungFront q z 1,13*spanRisePart q z r≤a (Nat.sqrt z)) :
    14*12^k*spanRiseLCM q z≤a (Nat.sqrt z)^(2*k) := by
  let e := rungFront q z 1
  let F := spanRisePart q z
  have hh : ∀ r∈e, 0<F r := by
    intro r hr
    exact Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (positive (Nat.mul_pos hq (tie_mass_div (Finset.mem_filter.mp hr).1).1))
  have hl : spanRiseLCM q z≤∏ r∈e,F r :=
    Nat.le_of_dvd (Finset.prod_pos hh)
      (Finset.lcm_dvd fun r hr=>Finset.dvd_prod_of_mem F hr)
  let B := a (Nat.sqrt z)/13
  have hp : 1≤B := by
    have := Nat.le_trans (Nat.le_sqrt.mpr (by omega : 14*14≤z))
      (above (by have := Nat.le_sqrt.mpr (by omega : 14*14≤z); omega)).le
    unfold B
    omega
  have hv : (∏ r∈e,F r) ≤ B^e.card := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' (fun r hr=>by have := hm r hr; unfold F B;omega)
  have hb := Nat.le_trans hl (Nat.le_trans hv (Nat.pow_le_pow_right hp hc))
  exact Nat.le_trans (Nat.mul_le_mul (span_rise_constant hk) hb) (by
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.mul_div_le _ _) _)

end A211384Rounding
#print axioms A211384Rounding.span_rise_constant
#print axioms A211384Rounding.span_rise_residual_bound
