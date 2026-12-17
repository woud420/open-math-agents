import A211384Dual18Prod
import A211384Edge18Verified

/-!
# Effective separation of small quotients below a common crossing
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

/-- An intermediate quotient is bounded by the product of two flank quotients. -/
theorem bracket (hxy : x≤y) (hyz : y<z) (hu : z≤2*x) :
    mult 2 y < mult 2 z * mult 2 x := by
  have h₁ := increasing (Nat.mul_lt_mul_of_pos_left hyz (by decide : 0<2))
  have h₂ := increasing.monotone hu
  rw [mult_eq 2 y,mult_eq 2 z] at h₁
  rw [mult_eq 2 x] at h₂
  have h₃ := h₂.trans (Nat.mul_le_mul_left (mult 2 x) (increasing.monotone hxy))
  apply Nat.lt_of_mul_lt_mul_right (a := a y)
  rw [mul_assoc]
  exact h₁.trans_le (Nat.mul_le_mul_left _ h₃)

/-- An odd multiple of k lies strictly between the two indices. -/
theorem odd_between (hk : 0<k) (hx : 8*k≤x) (hz : x+2*k<z) :
    ∃ y, 8≤y ∧ ¬2∣y ∧ x<k*y ∧ k*y<z := by
  let i := x/k
  have h₀ : k*i ≤ x := Nat.mul_div_le _ _
  have h₁ : x < k*(i+1) := Nat.lt_mul_div_succ x hk
  have h₂ : 8≤ i := (Nat.le_div_iff_mul_le hk).mpr hx
  rw [mul_add,mul_one] at h₁
  by_cases h : 2∣i
  · exact ⟨i+1,by omega,by omega,by rw [mul_add,mul_one];omega,by rw [mul_add,mul_one];omega⟩
  exact ⟨i+2,by omega,by omega,by rw [mul_add,mul_two];omega,by rw [mul_add,mul_two];omega⟩

theorem separation (hf : Failure 2 8 4 d) (hb : ¬BinaryLoss (2*d))
    (hx : 8*k≤x) (hz : z<d) (hk : 1<k) (ho : ¬2∣k)
    (h : 9*(mult 2 z * mult 2 x) ≤ 4*mult 2 k) :
    z≤x+2*k ∨ 2*x<z := by
  by_contra! hh
  obtain ⟨y,hy,ho',h₁,h₂⟩ := odd_between (by omega) hx hh.1
  have h₃ := binary_bound hk (by omega : 1<y) ho ho' (h₂.trans hz) hb
  have h₄ := bracket h₁.le h₂ hh.2
  have h₅ := Nat.le_mul_of_pos_left y (by omega : 0<k)
  have h₆ := Nat.mul_le_mul_left (mult 2 k) (hf.prior y hy (by omega))
  rw [mul_comm _ 4] at h₆
  omega

theorem tight (hf : Failure 2 8 4 d) (hb : ¬BinaryLoss (2*d))
    (hx : 1416≤x) (hz : z<d) (hu : mult 2 z * mult 2 x ≤36) :
    z≤x+354 ∨ 2*x<z := by
  have hs : mult 2 177=81 := by
    unfold mult
    rw [←table_eq (2*177) (by decide) (by decide),←table_eq 177 (by decide) (by decide)]
    decide +kernel
  exact separation hf hb (k:=177) (by omega) hz (by decide) (by decide) (by omega)

end A211384Edge18
#print axioms A211384Edge18.bracket
#print axioms A211384Edge18.odd_between
#print axioms A211384Edge18.separation
#print axioms A211384Edge18.tight
