import A211384Low18Powers
import A211384MidRatio

/-!
# The first loss at nine times a prime
-/
namespace A211384Low18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k H i : ℕ}

theorem first_nine (hl : FirstLow (9*q)) (hq : q.Prime) (he : ¬Earlier (18*q)) :
    M (9*q)=5*a (3*q) ∧ a (9*q)=15*a (3*q) ∧ a (18*q)=45*a (3*q) ∧
      mult 2 (9*q-1)=4 ∧ mult 2 (3*q)=5 ∧ 12∣a (3*q) ∧ ¬5∣a (3*q) := by
  have hn := hl.large
  have hi := hl.prev
  have hj := hl.2.1
  have hg := greedy (9*q) (by omega)
  have hf := three_jump hl.1 hj hi
  have h₀ := six_strict (m:=3*q) (by omega) (by omega) he
  rw [show 6*(3*q)=18*q by omega] at h₀
  have h₁ : TwoBases 3 q 3 := A211384Universal.Budget.raised Nat.prime_three hq 1
  have h₂ := (by decide : 4∣a 3).trans (term_dvd (dvd_mul_right 3 q))
  have h₃ : M (9*q) ∣ 5*a (3*q) := by
    rw [show 9*q=3*q*3 by omega,h₁.exact_lcm,show q*3=3*q by omega]
    exact Nat.lcm_dvd (by rw [show a (3*3)=20 by decide +kernel];exact Nat.mul_dvd_mul_left 5 h₂)
      (dvd_mul_left ..)
  have h₄ := pos (3*q) (by omega)
  have h₅ : M (9*q)=5*a (3*q) := by
    rw [show 2*(9*q)=18*q by omega] at hf
    obtain ⟨b,hb⟩ := h₃
    by_cases h : b≤1
    · interval_cases b <;> omega
    have := Nat.mul_le_mul_left (M (9*q)) (show 2≤b by omega)
    omega
  have h₆ := mult_eq 2 (9*q)
  rw [show 2*(9*q)=18*q by omega] at h₆
  have h₇ : mult 2 (9*q)=3 := by
    by_contra! hh
    have := Nat.mul_le_mul_right (a (9*q)) (show mult 2 (9*q)≤2 by omega)
    omega
  rw [h₇] at h₆
  have h₈ : a (9*q)=15*a (3*q) := by
    obtain ⟨b,hb⟩ := modulus_dvd (by omega : 3≤9*q)
    have h : b≤3 := by
      apply Nat.le_of_mul_le_mul_left _ (modulus_pos (by omega : 3≤9*q))
      rw [←hb,mul_comm _ 3]
      exact hf.2.1
    interval_cases b <;> omega
  have h₉ : a (18*q)=45*a (3*q) := by omega
  have h₁₀ : mult 2 (9*q-1)=4 := by
    by_contra! hh
    have := Nat.mul_le_mul_right (a (9*q-1)) (show 5 ≤ mult 2 (9*q-1) by omega)
    rw [←mult_eq] at this
    have := increasing (show 2*(9*q-1)<18*q by omega)
    omega
  have h₁₁ := A211384Edge18.fourth (m:=3*q) (by omega)
  have hm : 2^127≤3*q := by
    by_contra! hh
    have hh' := A211384Universal.Budget.effective (m:=3*q) (z:=18*q)
      (by omega) (by norm_num at hh ⊢;omega) (by omega)
    omega
  have h₁₂ := Mid.double_tenth (m:=6*q) (n:=18*q) (by omega) (by omega) le_rfl he
  have h₁₃ := term_dvd (show 6*q∣18*q from ⟨3,by omega⟩)
  have h₁₄ := mult_eq 2 (3*q)
  rw [show 2*(3*q)=6*q by omega] at h₁₄
  rw [h₁₄,h₉] at h₁₃
  have h₁₅ := Nat.dvd_of_mul_dvd_mul_right h₄ h₁₃
  have h₁₆ := before_low hl (n:=3*q) (by omega) (by omega)
  have h₁₇ := Nat.lt_of_mul_lt_mul_right
    (show mult 2 (3*q)*a (3*q)<8*a (3*q) by omega)
  have h₁₈ : mult 2 (3*q)=5 := by interval_cases mult 2 (3*q) <;> omega
  rw [h₁₈] at h₁₄
  have h₁₉ := (by decide : 3∣a 2).trans (term_dvd (show 2∣6*q by omega))
  refine ⟨h₅,h₈,h₉,h₁₀,h₁₈,by omega,?_⟩
  intro hh
  have hh' : 20∣a (3*q) := Nat.lcm_dvd h₂ hh
  have hD : M (9*q) ∣ a (3*q) := by
    rw [show 9*q=3*q*3 by omega,h₁.exact_lcm,show q*3=3*q by omega]
    exact Nat.lcm_dvd (by rwa [show a (3*3)=20 by decide +kernel]) dvd_rfl
  have := Nat.le_of_dvd h₄ hD
  omega

end A211384Low18
#print axioms A211384Low18.first_nine
