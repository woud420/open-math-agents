import A211384Track22RecoverScaleDen

/-!
# Clearing the three endpoints 2, 3 and 4 at once
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Polynomial Finset

noncomputable def scalePoly (n : ℕ) : ℤ[X] :=
  (X-Polynomial.C 2)^(2*n)*(X-Polynomial.C 3)^(2*n+1)*(X-Polynomial.C 4)^n

theorem scale_deg (n : ℕ) :
    (scalePoly n).natDegree ≤ 2*n+(3*n+1) := by
  refine natDegree_mul_le.trans ((Nat.add_le_add_right natDegree_mul_le _).trans ?_)
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
  omega

theorem clears.product {P R : ℤ[X]} (ha : clears P i v) (hb : clears R j v) :
    clears (P*R) (i+j) v := by
  intro k
  rw [coeff_mul,sum_mul,pow_add]
  apply dvd_sum
  intro d hd
  rw [←mem_antidiagonal.mp hd,pow_add,mul_mul_mul_comm]
  exact mul_dvd_mul (ha _) (hb _)

theorem scale_four {P : ℤ[X]} (hc : clears P (2*n) 2) :
    clears P n 4 := by
  intro i
  have hh := hc i
  change (2:ℤ)^(2*n) ∣ P.coeff i*2^i at hh
  change (4:ℤ)^n ∣ P.coeff i*4^i
  rw [show (4:ℤ)=2^2 by norm_num,←pow_mul,←pow_mul]
  exact hh.trans (mul_dvd_mul_left _ (pow_dvd_pow _ (by omega)))

theorem scale_clear (n : ℕ) :
    clears (scalePoly n) (2*n) 2 ∧ clears (scalePoly n) (2*n) 3 ∧
    clears (scalePoly n) (2*n) 4 := by
  have c₂ : clears ((X-Polynomial.C 2)^(2*n)) (2*n) 2 := by
    simpa using clear_factor 2 (2*n)
  have c₃ : clears ((X-Polynomial.C 3)^(2*n+1)) (2*n) 3 := by
    rw [pow_succ]
    exact clears.mul (by simpa using clear_factor 3 (2*n)) _
  have c₄ : clears ((X-Polynomial.C 4)^n) n 4 := by
    simpa using clear_factor 4 n
  have h := scale_four c₂
  unfold scalePoly
  refine ⟨(c₂.mul _).mul _,?_,?_⟩
  · rw [mul_comm ((X-Polynomial.C 2)^(2*n))]
    exact (c₃.mul _).mul _
  have hh := (h.mul ((X-Polynomial.C 3)^(2*n+1))).product c₄
  rwa [←two_mul] at hh

theorem scale_grow {P : ℤ[X]} (hv : v ≤ 4)
    (hp : ∀ i, (P.coeff i).natAbs ≤ t) (m i : ℕ) :
    ((P*(X-Polynomial.C (v:ℤ))^m).coeff i).natAbs ≤ t*8^m := by
  induction m generalizing i with
  | zero => simpa using hp i
  | succ m ih =>
    rw [pow_succ,←mul_assoc,Nat.pow_succ,←Nat.mul_assoc]
    exact logBlock_grow (by omega : v+1 ≤ 8) ih _

theorem scale_height (n i : ℕ) : ((scalePoly n).coeff i).natAbs ≤ 8^(5*n+1) := by
  have h (j : ℕ) : ((1:ℤ[X]).coeff j).natAbs ≤ 1 := by simp [coeff_one];split <;> simp
  have h' := scale_grow (by decide : 4 ≤ 4) (scale_grow (by decide : 3 ≤ 4)
    (scale_grow (by decide : 2 ≤ 4) h (2*n)) (2*n+1)) n i
  norm_num only [Nat.cast_ofNat,one_mul,←Nat.pow_add] at h'
  rw [show 5*n+1=2*n+(2*n+1)+n by omega]
  exact h'

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_deg
#print axioms A211384Rounding.LastFall.clears.product
#print axioms A211384Rounding.LastFall.scale_four
#print axioms A211384Rounding.LastFall.scale_clear
#print axioms A211384Rounding.LastFall.scale_grow
#print axioms A211384Rounding.LastFall.scale_height
