import A211384Track21ThreeCubeStrong
import A211384Track20FirstCrossComplete

/-!
# Large tripling quotients at every sufficiently distant base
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


theorem high_three_double (he : ¬Decrease N) (hn : 3*n≤N) (hx : 1<x)
    (hl : 4*x≤n) : mult 2 x< mult 3 n := by
  obtain ⟨j,hj,ho,ha,hb⟩ := odd_round (by omega : 0<x) n
  have hu : 2*(j*x)<3*n := by omega
  have h₀ := mono_product he (by decide : 0<2) hx hj (.inr ho)
    (by rw [mul_assoc];exact hu.trans_le hn)
  have h₁ := (Nat.mul_le_mul h₀ (increasing.monotone ha)).trans_lt
    (by rw [←mult_eq];exact increasing hu)
  rw [mult_eq 3 n] at h₁
  exact Nat.lt_of_mul_lt_mul_right h₁

theorem high_three_chain (he : ¬Decrease N) (hn : 3*n≤N) (hx : 1<x) (i : ℕ)
    (hl : 2*2^i*x≤n) : mult (2^i) x≤ mult 3 n^i := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero]
    exact Nat.le_of_mul_le_mul_right (by rw [←mult_eq,one_mul,one_mul]) (pos _ (by omega : 0<x))
  | succ i ih =>
    rw [pow_succ',←mul_assoc,show 2*2=4 by decide,mul_assoc] at hl
    have h₀ := ih (by rw [mul_assoc];omega)
    have h₁ := high_three_double he hn (hx.trans_le
      (Nat.le_mul_of_pos_left x (by positivity : 0<2^i))) hl
    have h₂ := Nat.mul_le_mul h₁.le h₀
    rw [pow_succ',pow_succ']
    apply Nat.le_of_mul_le_mul_right _ (pos _ (by omega : 0<x))
    apply le_trans _ (Nat.mul_le_mul_right (a x) h₂)
    rw [mul_assoc _ (mult _ _),←mult_eq (2^i),←mult_eq 2,←mult_eq (2*2^i),mul_assoc]

set_option exponentiation.threshold 25000 in
theorem high_three_far (he : ¬Decrease N) (hn : 3*n≤N) (hl : 5007974400≤n) :
    2^2378< mult 3 n := by
  have h₀ := high_three_chain he hn (by decide : 1<4890600) 9 (by omega)
  have h₁ := increasing (show 357*4890600<2^9*4890600 by decide)
  rw [mult_eq 357 4890600,mult_eq (2^9) 4890600] at h₁
  have h₂ := (A211384Short.Mid.large_357.trans (Nat.lt_of_mul_lt_mul_right h₁)).trans_le h₀
  by_contra! h
  exact h₂.not_ge ((Nat.pow_le_pow_left h 9).trans (by decide +kernel))

set_option exponentiation.threshold 3000 in
theorem high_three_cap {k : ℕ} (hk : k≤4) (hz : 0<z) (hu : z≤1250000) :
    mult k z≤2^2000 := by
  have h₁ := binary_high_cap hz (by omega)
  have h₂ := binary_high_cap (by omega : 1≤2*z) (by omega)
  have h₃ := Nat.mul_le_mul_right (a z) (Nat.mul_le_mul h₂ h₁)
  rw [mul_assoc,←mult_eq,←mult_eq,←pow_add] at h₃
  rw [←mul_assoc 2 2,show 2*2=4 by decide] at h₃
  have h₄ := (increasing.monotone (Nat.mul_le_mul_right z hk)).trans h₃
  rw [mult_eq k z] at h₄
  exact Nat.le_of_mul_le_mul_right h₄ (pos _ hz)

end A211384Track20
#print axioms A211384Track20.high_three_double
#print axioms A211384Track20.high_three_chain
#print axioms A211384Track20.high_three_far
#print axioms A211384Track20.high_three_cap
