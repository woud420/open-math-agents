import A211384Track20FirstLarge

/-!
# Transferring a binary decrease to a larger base at the same product
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 1000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
private theorem small_semi {b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp' : p ≤ b) (hq' : q ≤ b) : M (p*q) ≤ a b^3 := by
  have h₅ := Nat.le_of_dvd (Nat.mul_pos (pos _ hp.pos) (pos _ hq.pos))
    ((semi_upper hp hq).trans (Nat.lcm_dvd_mul ..))
  have h₆ := h₅.trans (Nat.mul_le_mul (increasing.monotone hp') (increasing.monotone hq'))
  rw [←sq] at h₆
  exact h₆.trans (Nat.pow_le_pow_right (pos b (by have := hp.pos;omega)) (by decide))

private theorem first_initial : 2^36 ≤ a 12000 := by
  rw [←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem First.binary (h : First 2 q z) (hz : z≤8644) :
    ∃ r t, First 2 r t ∧ 2*r*t=2*q*z ∧ 12000≤t := by
  have h₀ := h.two_finite
  have h₁ := two_cap h.hz hz
  rw [mult_eq] at h₁
  have h₂ := h.hd.trans_le (Nat.le_of_mul_le_mul_right h₁
    (pos _ (by have := h.hz;omega)))
  let n := q*z
  change mult 2 n<2^36 at h₂
  have hn : 2500000<n := by by_contra! hh;exact h₂.not_ge (wide_seed (by omega) hh)
  have h₃ := greedy n (by omega)
  have h₄ := Nat.mul_le_mul_right (a (n-1))
    (high_double h.prior (n:=n-1) (by omega) (by rw [mul_assoc];unfold n at *;omega))
  have h₅ := increasing (show 2*(n-1)<2*n by omega)
  have h₆ := Nat.mul_le_mul_right (a n) (show mult 2 n≤2^36-1 by omega)
  rw [←mult_eq] at h₄ h₆
  by_cases hs : ∀ r t : ℕ, r.Prime → r≠2 → n=r*t → t<12000
  · rcases high_modulus hn hs with ⟨m,hm,hb⟩|⟨i,j,hi,hj,hi₀,hj₀,hh⟩|hp
    · have h₇ := Nat.mul_le_mul_right (a m) (high_triple h.prior (n:=m)
        (by omega) (by rw [mul_assoc];change 3*m<2*n;omega))
      rw [←mult_eq] at h₇
      have h₈ := increasing (show 3*m<2*n by omega)
      omega
    · have hh' := small_semi hi hj (by omega : i≤48000) (by omega : j≤48000)
      rw [←hh] at hh'
      have h₉ := (Nat.mul_le_mul_left (2^128) hh').trans high_ratio
      have h₁₀ := increasing (show 1664100<n by omega)
      omega
    have h₇ := OMA.A211384.prime_increment n (by omega) hp
    have h₈ := first_initial
    have h₉ := h₈.trans (increasing.monotone (show 12000≤n-1 by omega))
    omega
  push Not at hs
  obtain ⟨r,t,hr,ho,he,ht⟩ := hs
  have h₇ : t<n := by rw [he];simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (show 0<t by omega)
  have h₈ := high_double h.prior ht (by rw [mul_assoc];exact Nat.mul_lt_mul_of_pos_left h₇ (by decide))
  have hu : 2*r*t=2*q*z := by rw [mul_assoc,←he,mul_assoc]
  exact ⟨r,t,⟨Nat.prime_two,hr,.inr ho,by omega,by rw [←he];exact h₂.trans_le h₈,
    by rw [hu];exact h.prior⟩,hu,ht⟩

end A211384Track20
#print axioms A211384Track20.First.binary
