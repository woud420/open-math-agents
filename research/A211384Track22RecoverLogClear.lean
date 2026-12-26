import A211384Track22RecoverLogPrimitive

/-!
# Clearing all three rational parts with a single denominator
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial Finset
variable {P R : ℤ[X]}

theorem clears.mul (hc : clears P n v) (R : ℤ[X]) : clears (P*R) n v := by
  intro j
  rw [coeff_mul,sum_mul]
  apply dvd_sum
  intro d hd
  rw [←mem_antidiagonal.mp hd,pow_add,mul_mul_mul_comm]
  exact dvd_mul_of_dvd_left (hc _) _

theorem clear_factor (v n : ℕ) : clears ((X-Polynomial.C (v:ℤ))^n) n v := by
  intro j
  rw [sub_eq_add_neg,←map_neg,coeff_X_add_C_pow,mul_right_comm,neg_pow]
  refine dvd_mul_of_dvd_left ?_ _
  rw [mul_assoc,←pow_add]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

theorem clear_at (hv : 0 < v) (hc : clears P n v) (hp : P.natDegree ≤ 128*n) :
    ∃ r : ℤ, (Nat.lcmUpto (128*n):ℝ)*logPrimitive P n v =
      (Nat.lcmUpto (128*n):ℝ)*(P.coeff n:ℝ)*Real.log v+r := by
  let D : ℝ := Nat.lcmUpto (128*n)
  let f (j : ℕ) : ℝ := D*((P.coeff j:ℝ)*logAtom ((j:ℤ)-n) v)
  let T := range (P.natDegree+1)
  have hh : ∀ j ∈ T, ∃ r : ℤ, f j =
      (if j=n then D*(P.coeff n:ℝ)*Real.log v else 0)+r := by
    intro j hj
    by_cases he : j=n
    · subst j
      exact ⟨0,by simp [f,logAtom,mul_assoc]⟩
    obtain ⟨r,hr⟩ := logAtom_eval hc hv (by have := mem_range.mp hj;omega : j ≤ 128*n) he
    exact ⟨r,by rw [if_neg he,zero_add];exact hr⟩
  choose! g hg using hh
  refine ⟨∑ j ∈ T, g j,?_⟩
  rw [logPrimitive,Finset.sum_apply,mul_sum,Int.cast_sum]
  have hsum := sum_congr (rfl : T=T) hg
  rw [sum_add_distrib,sum_ite_eq'] at hsum
  change (∑ j ∈ T, f j) = _
  rw [hsum]
  by_cases ht : n ∈ T
  · rw [if_pos ht]
  have he := coeff_eq_zero_of_natDegree_lt
    (by have := not_lt.mp (mt mem_range.mpr ht);omega : P.natDegree < n)
  rw [if_neg ht,he,Int.cast_zero,mul_zero,zero_mul]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.clears.mul
#print axioms A211384Rounding.LastFall.clear_factor
#print axioms A211384Rounding.LastFall.clear_at
