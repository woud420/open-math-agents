import A211384GreedySystem

/-!
# Descent for a prime-power half-index term outside two explicit possibilities
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem half_power_descent {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 32≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hr : r.Prime) (hk : a q=r^k) :
    let K := mult 2 (q-1)
    let L := mult 2 q
    let E := a q
    (K=E+2 ∧ L=K) ∨ (K=9*E ∧ L+6=9*E) ∨ Earlier (p^2) := by
  intro K L E
  by_cases hm : Earlier (p^2)
  · exact .inr (.inr hm)
  obtain ⟨m,z,v,h₀,_,_,_,_,_,h₁,_⟩ := exact_double (by omega) hu hp hq he hm ha
  have h₂ : 3≤K := le_trans (by omega : 3≤m+1) h₁
  obtain ⟨h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ :=
    square_data hp hq (by omega) he hu ha
  have h₁₃ : 32≤E := hq₀.trans (increasing.id_le q)
  have h₁₄ := quotient_classes (show 2≤K by omega) (show 1<E by omega) h₉
    (factor_two hr hk h₄ (pos p hp.pos) h₁₂)
  have h₁₅ := force_three h₁₃ h₃ h₂ h₅ h₆ h₇ h₈ h₁₀ h₁₁ h₁₄
  have h₁₆ : 3∣a (p-1)/a (q-1) := by
    rw [show p-1=2*(q-1) by omega];exact h₁₅
  have h₁₇ : p-1∣p^2-1 := by
    rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
    exact dvd_mul_left ..
  exact (power_pair hp hq (by omega) he hu ha ⟨2,by omega⟩ h₁₇ h₁₆ hr hk).imp_right Or.inl

#print axioms half_power_descent
end A211384Greedy
