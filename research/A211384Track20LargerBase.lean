import A211384Track20LargerMod
import A211384Track20FirstCrossComplete

/-!
# An odd-prime cofactor above one hundred thousand at every first binary decrease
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
theorem First.binary_transfer (h : First 2 q z) (hv : mult 2 (q*z)<2^122) :
    ∃ r t, First 2 r t ∧ 2*r*t=2*q*z ∧ 120000≤t ∧
      ∀ s ∈ (q*z).primeFactors, s≠2 → 120000≤q*z/s → First 2 s (q*z/s) := by
  let n := q*z
  have hn : 2500000<n := by have := h.product;rw [mul_assoc] at this;unfold n;omega
  have he : ¬Decrease (2*n) := by unfold n;rw [←mul_assoc];exact h.prior
  have h₀ := Nat.mul_le_mul_right (a (n-1))
    (high_binary he (by omega : 120000≤n-1) (by omega))
  have h₁ := Nat.mul_le_mul_right (a n) (show mult 2 n≤2^122-1 by exact Nat.le_sub_one_of_lt hv)
  rw [←mult_eq] at h₀ h₁
  have h₂ := increasing (by omega : 2*(n-1)<2*n)
  have h₃ := greedy n (by omega)
  obtain ⟨r,hr,hr',hz⟩ := large_odd_factor he hn le_rfl (by omega) hv
  have aux : ∀ s ∈ n.primeFactors, s≠2 → 120000≤n/s → First 2 s (n/s) := by
    intro s hs hs' ht
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hs
    have h₄ := Nat.div_lt_self (by omega : 0<n) hp.one_lt
    have h₅ := high_binary he ht (by omega)
    exact ⟨Nat.prime_two,hp,.inr hs',by omega,by rw [Nat.mul_div_cancel' hd];exact hv.trans_le h₅,
      by rw [mul_assoc,Nat.mul_div_cancel' hd];exact he⟩
  exact ⟨r,n/r,aux r hr hr' hz,by rw [mul_assoc,Nat.mul_div_cancel'
    (Nat.dvd_of_mem_primeFactors hr),mul_assoc],hz,aux⟩

theorem TopBase.binary_floor (h : TopBase 2 q z) : 105105≤z := by
  by_contra! hz
  obtain ⟨r,t,ht,he,hs,_⟩ := h.toFirst.binary_transfer (h.hd.trans_le
    (high_cap_two h.hz (by omega)))
  have := h.maximal ht he
  omega

end A211384Track20
#print axioms A211384Track20.First.binary_transfer
#print axioms A211384Track20.TopBase.binary_floor
