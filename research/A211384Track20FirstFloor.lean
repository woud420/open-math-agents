import A211384Track20FirstCeiling
import A211384Track20FirstBand2
import A211384Track20FirstBand3
import A211384Track20FirstBand5

/-!
# The finite alternatives and the endpoint tripling bound
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
theorem First.two_finite (h : First 2 q z) : 12000<q*z := by
  have hq : 3≤q := by have := h.ho;have := h.hq.two_le;omega
  by_contra! h₀
  exact h.hd.not_ge (finite_row_2 h.hz (Nat.mul_le_mul_right z hq) h₀)

theorem First.three_finite (h : First 3 q z) (hq : 3≤q) : 48000<q*z := by
  by_contra! h₀
  exact h.hd.not_ge (finite_row_3 h.hz (Nat.mul_le_mul_right z hq) h₀)

theorem First.five (h : First 5 q z) (hq : 5≤q) : 14195<z := by
  have h₀ : 48000<q*z := by
    by_contra! hh
    exact h.hd.not_ge (finite_row_5 h.hz (Nat.mul_le_mul_right z hq) hh)
  by_contra! hh
  have h₁ := Nat.mul_le_mul_right (a (q*z)) (high_triple h.prior (n:=q*z) (by omega)
    (by rw [mul_assoc];omega))
  have h₂ := five_cap h.hz hh
  rw [mult_eq] at h₂
  rw [←mult_eq] at h₁
  have h₃ := h₁.trans (increasing.monotone (show 3*(q*z)≤5*(q*z) by omega))
  rw [mult_eq 5] at h₃
  exact h.hd.not_ge ((Nat.le_of_mul_le_mul_right h₂ (pos _ (by have := h.hz;omega))).trans
    (Nat.le_of_mul_le_mul_right h₃ (pos _ (by omega))))

theorem First.three (h : First 3 q z) (hq : 3≤q) (hz : z≤37939) :
    ∃ r t, First 3 r t ∧ 3*r*t=3*q*z ∧ 48000≤t := by
  have h₀ := h.three_finite hq
  have h₁ := three_cap h.hz hz
  rw [mult_eq] at h₁
  have h₂ := h.hd.trans_le (Nat.le_of_mul_le_mul_right h₁
    (pos _ (by have := h.hz;omega)))
  let n := q*z
  change mult 3 n<2^128 at h₂
  have hn : 1664100<n := by
    by_contra! hh
    exact h₂.not_ge (high_seed (by omega) hh)
  by_cases hs : ∀ r ∈ n.primeFactors, n/r<48000
  · have h₃ := greedy n (by omega)
    have h₄ := (Nat.mul_le_mul_left (2^128) (bound_modulus hn hs)).trans high_ratio
    have h₅ := increasing hn
    have h₆ := Nat.mul_le_mul_right (a (n-1))
      (high_triple h.prior (n:=n-1) (by omega) (by rw [mul_assoc];unfold n at *;omega))
    have h₇ := increasing (show 3*(n-1)<3*n by omega)
    have h₈ := Nat.mul_le_mul_right (a n) (show mult 3 n≤2^128-1 by omega)
    rw [←mult_eq] at h₆ h₈
    omega
  push Not at hs
  obtain ⟨r,hr,ht⟩ := hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have he : 3*r*(n/r)=3*q*z := by rw [mul_assoc,Nat.mul_div_cancel' hd,mul_assoc 3 q]
  have h₃ := Nat.div_lt_self (show 0<n by omega) hp.one_lt
  have h₄ := high_triple h.prior ht (by rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left h₃ (by decide))
  refine ⟨r,n/r,⟨Nat.prime_three,hp,.inl (by decide),by omega,?_,by rw [he];exact h.prior⟩,he,ht⟩
  rw [Nat.mul_div_cancel' hd]
  exact h₂.trans_le h₄

end A211384Track20
#print axioms A211384Track20.First.two_finite
#print axioms A211384Track20.First.three_finite
#print axioms A211384Track20.First.five
#print axioms A211384Track20.First.three
