import A211384Track20FirstEnd

/-!
# A uniform lower bound on the base of a witness at the first decrease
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
theorem First.raise_ordered (h : First p q z) (ho : p≤q) :
    ∃ r s t, First r s t ∧ r*s*t=p*q*z ∧ 8645≤t ∧ z≤t ∧
      (r≠2 ∧ s≠2 → 10990≤t) := by
  have hp := h.hp.two_le
  by_cases h₂ : p=2
  · subst p
    by_cases hz : z≤8644
    · obtain ⟨r,t,h',he,ht⟩ := h.binary hz
      exact ⟨2,r,t,h',he,by omega,by omega,by omega⟩
    exact ⟨2,q,z,h,rfl,by omega,le_rfl,by omega⟩
  by_cases h₃ : p=3
  · subst p
    by_cases hz : z≤37939
    · obtain ⟨r,t,h',he,ht⟩ := h.three ho hz
      exact ⟨3,r,t,h',he,by omega,by omega,by omega⟩
    exact ⟨3,q,z,h,rfl,by omega,le_rfl,by omega⟩
  have hz : 10990≤z := by
    by_cases h₅ : p=5
    · subst p
      have := h.five ho
      omega
    have := h.hp.eq_two_or_odd
    exact h.large_pair (by omega) ho
  exact ⟨p,q,z,h,rfl,by omega,le_rfl,fun _ => hz⟩

theorem First.raise_base (h : First p q z) :
    ∃ r s t, First r s t ∧ r*s*t=p*q*z ∧ 8645≤t ∧ z≤t ∧
      (r≠2 ∧ s≠2 → 10990≤t) := by
  rcases le_total p q with ho|ho
  · exact h.raise_ordered ho
  rw [mul_comm p q]
  exact h.swap.raise_ordered ho

theorem large_iff : Decrease N ↔ ∃ p q z, First p q z ∧ p*q*z<N ∧
    8645≤z ∧ (p≠2 ∧ q≠2 → 10990≤z) := by
  rw [first_iff]
  constructor
  · rintro ⟨p,q,z,h,hl⟩
    obtain ⟨r,s,t,h',he,ht,_,hu⟩ := h.raise_base
    exact ⟨r,s,t,h',by omega,ht,hu⟩
  rintro ⟨p,q,z,h,hl,_⟩
  exact ⟨p,q,z,h,hl⟩

end A211384Track20
#print axioms A211384Track20.First.raise_ordered
#print axioms A211384Track20.First.raise_base
#print axioms A211384Track20.large_iff
