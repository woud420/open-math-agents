import A211384Track20LargerTriMod
import A211384Track20LargerOdd

/-!
# Large witnesses at the very first product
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
theorem First.ternary_transfer (h : First 3 q z) (hz : z≤120889) :
    ∃ r t, First 3 r t ∧ 3*r*t=3*q*z ∧ 150000≤t := by
  let n := q*z
  have hv : mult 3 n<2^220 := h.hd.trans_le (high_cap_three h.hz hz)
  have hn : 1664100<n := by have := h.product;rw [mul_assoc] at this;unfold n;omega
  have he : ¬Decrease (3*n) := by unfold n;rw [←mul_assoc];exact h.prior
  have h₀ := Nat.mul_le_mul_right (a (n-1))
    (high_ternary he (by omega : 150000≤n-1) (by omega))
  have h₁ := Nat.mul_le_mul_right (a n) (show mult 3 n≤2^220-1 by omega)
  rw [←mult_eq] at h₀ h₁
  have h₂ := increasing (by omega : 3*(n-1)<3*n)
  have h₃ := greedy n (by omega)
  obtain ⟨r,hr,ht⟩ := large_tri_factor hn (by omega) hv
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have h₄ := Nat.div_lt_self (by omega : 0<n) hp.one_lt
  have h₅ := high_ternary he ht (by omega)
  exact ⟨r,n/r,⟨Nat.prime_three,hp,.inl (by decide),by omega,
    by rw [Nat.mul_div_cancel' hd];exact hv.trans_le h₅,
    by rw [mul_assoc,Nat.mul_div_cancel' hd];exact he⟩,
    by rw [mul_assoc,Nat.mul_div_cancel' hd,mul_assoc],ht⟩

theorem TopBase.ternary_floor (h : TopBase 3 q z) : 120890≤z := by
  by_contra! hz
  obtain ⟨r,t,ht,he,hs⟩ := h.toFirst.ternary_transfer (by omega)
  have := h.maximal ht he
  omega

theorem First.strong_ordered (h : First p q z) (ho : p≤q) :
    ∃ r s t, First r s t ∧ r*s*t=p*q*z ∧ 105105≤t ∧ z≤t ∧
      (r≠2 ∧ s≠2 → 120890≤t) ∧ (5≤r ∧ 5≤ s → 142643≤t) := by
  have hp := h.hp.two_le
  by_cases h₂ : p=2
  · subst p
    obtain ⟨s,t,h',he,ht,_⟩ := h.top_base
    exact ⟨2,s,t,h'.toFirst,he,h'.binary_floor,ht,by omega,by omega⟩
  by_cases h₃ : p=3
  · subst p
    obtain ⟨s,t,h',he,ht,_⟩ := h.top_base
    have := h'.ternary_floor
    exact ⟨3,s,t,h'.toFirst,he,by omega,ht,by omega,by omega⟩
  have := h.hp.eq_two_or_odd
  have := h.five_floor (by omega) ho
  exact ⟨p,q,z,h,rfl,by omega,le_rfl,by omega,by omega⟩

theorem First.strong_base (h : First p q z) :
    ∃ r s t, First r s t ∧ r*s*t=p*q*z ∧ 105105≤t ∧ z≤t ∧
      (r≠2 ∧ s≠2 → 120890≤t) ∧ (5≤r ∧ 5≤ s → 142643≤t) := by
  rcases le_total p q with ho|ho
  · exact h.strong_ordered ho
  rw [mul_comm p q]
  exact h.swap.strong_ordered ho

theorem strong_iff : Decrease N ↔ ∃ p q z, First p q z ∧ p*q*z<N ∧
    105105≤z ∧ (p≠2 ∧ q≠2 → 120890≤z) ∧ (5≤p ∧ 5≤q → 142643≤z) := by
  rw [first_iff]
  constructor
  · rintro ⟨p,q,z,h,hl⟩
    obtain ⟨r,s,t,h',he,ht,_,hu⟩ := h.strong_base
    exact ⟨r,s,t,h',by omega,ht,hu⟩
  rintro ⟨p,q,z,h,hl,_⟩
  exact ⟨p,q,z,h,hl⟩

end A211384Track20
#print axioms A211384Track20.First.ternary_transfer
#print axioms A211384Track20.TopBase.ternary_floor
#print axioms A211384Track20.First.strong_ordered
#print axioms A211384Track20.First.strong_base
#print axioms A211384Track20.strong_iff
