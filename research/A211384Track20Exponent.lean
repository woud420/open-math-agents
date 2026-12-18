import A211384Track20TwentyFour

/-!
# A lower bound on the square parameter or a localized decrease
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
variable {L T : ℕ}

theorem three_twos
    (hl : ∀ i, min m n≤ i → i≤6*max m n → L≤ mult 2 i)
    (ht : T≤ mult 3 n) :
    L^3*T*(a m*a n) ≤ a (4*m)*a (6*n) ∧
    L^3*T*(a m*a n) ≤ a (2*m)*a (12*n) := by
  have h₁ : L*a m≤a (2*m) := by
    rw [mult_eq];exact Nat.mul_le_mul_right _ (hl _ (by omega) (by omega))
  have h₂ : L^2*a m≤a (4*m) := by
    rw [sq,mul_assoc,show 4*m=2*(2*m) by omega,mult_eq 2 (2*m)]
    exact Nat.mul_le_mul (hl _ (by omega) (by omega)) h₁
  have h₃ : T*a n≤a (3*n) := by rw [mult_eq];exact Nat.mul_le_mul_right _ ht
  have h₄ : L*(T*a n)≤a (6*n) := by
    rw [show 6*n=2*(3*n) by omega,mult_eq 2 (3*n)]
    exact Nat.mul_le_mul (hl _ (by omega) (by omega)) h₃
  have h₅ : L*(L*(T*a n))≤a (12*n) := by
    rw [show 12*n=2*(6*n) by omega,mult_eq 2 (6*n)]
    exact Nat.mul_le_mul (hl _ (by omega) (by omega)) h₄
  constructor
  · exact (le_of_eq (by ring)).trans (Nat.mul_le_mul h₂ h₄)
  exact (le_of_eq (by ring)).trans (Nat.mul_le_mul h₁ h₅)

theorem alternatives (hp : p.Prime) (hu : Bad (p^2)) :
    Across p 24 ∨ Decrease (12*(p+1)+1) ∨
    (2^43≤ scale p ∧ (48001≤p → 2^228≤ scale p)) := by
  have hp₀ : 2200<p := by
    by_contra! h
    exact bounded _ ((Nat.pow_le_pow_left h 2).trans (by decide)) hu
  by_cases h : Across p 24
  · exact .inl h
  by_cases he : Decrease (12*(p+1)+1)
  · exact .inr (.inl he)
  right
  right
  constructor
  · have hb := across_bound (b:=512^3*(512*511*59)) hp (by omega) hu h (by
      intro m n hmn
      apply three_twos
      · intro i hi hi'
        exact double_floor (small he) (by omega) (by omega)
      exact (triple_floor (small he) (by omega) (by omega)).le)
    omega
  intro hp'
  have hb := across_bound (b:=(2^36)^3*(2^128)) hp (by omega) hu h (by
    intro m n hmn
    apply three_twos
    · intro i hi hi'
      exact high_double he (by omega) (by omega)
    exact high_triple he (by omega) (by omega))
  omega

end A211384Track20
#print axioms A211384Track20.three_twos
#print axioms A211384Track20.alternatives
