import A211384Track21ThreeCubeChain

/-!
# Stronger quadrupling by six exact triplings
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


theorem high_four_triple (he : ¬Decrease N) (hn : 4*n≤N) (hx : 1<x)
    (hl : 3*x≤n) : mult 3 x< mult 4 n := by
  let j := (n-1)/x+1
  have h₀ := Nat.div_add_mod (n-1) x
  have h₁ := Nat.mod_lt (n-1) (by omega : 0<x)
  have hj : 0<j := Nat.succ_pos _
  have hj' : j*x=x*((n-1)/x)+x := by unfold j;ring
  have ha : n≤j*x := by omega
  have hu : 3*(j*x)<4*n := by omega
  have h₀ := mono_product he (by decide : 0<3) hx hj (.inl (by decide))
    (by rw [mul_assoc];exact hu.trans_le hn)
  have h₁ := (Nat.mul_le_mul h₀ (increasing.monotone ha)).trans_lt
    (by rw [←mult_eq];exact increasing hu)
  rw [mult_eq 4 n] at h₁
  exact Nat.lt_of_mul_lt_mul_right h₁

theorem high_four_chain (he : ¬Decrease N) (hn : 4*n≤N) (hx : 1<x) (i : ℕ)
    (hl : 3^i*x≤n) : mult (3^i) x≤ mult 4 n^i := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero]
    exact Nat.le_of_mul_le_mul_right (by rw [←mult_eq,one_mul,one_mul]) (pos _ (by omega : 0<x))
  | succ i ih =>
    rw [pow_succ',mul_assoc] at hl
    have h₀ := ih (by omega)
    have h₁ := high_four_triple he hn (hx.trans_le
      (Nat.le_mul_of_pos_left x (by positivity : 0<3^i))) hl
    have h₂ := Nat.mul_le_mul h₁.le h₀
    rw [pow_succ',pow_succ']
    apply Nat.le_of_mul_le_mul_right _ (pos _ (by omega : 0<x))
    apply le_trans _ (Nat.mul_le_mul_right (a x) h₂)
    rw [mul_assoc _ (mult _ _),←mult_eq (3^i),←mult_eq 3,←mult_eq (3*3^i),mul_assoc]

set_option exponentiation.threshold 25000 in
theorem high_four_far (he : ¬Decrease N) (hn : 4*n≤N) (hl : 3565247400≤n) :
    2^3568< mult 4 n := by
  have h₀ := high_four_chain he hn (by decide : 1<4890600) 6 (by omega)
  have h₁ := increasing (show 357*4890600<3^6*4890600 by decide)
  rw [mult_eq 357 4890600,mult_eq (3^6) 4890600] at h₁
  have h₂ := (A211384Short.Mid.large_357.trans (Nat.lt_of_mul_lt_mul_right h₁)).trans_le h₀
  by_contra! h
  exact h₂.not_ge ((Nat.pow_le_pow_left h 6).trans (by decide +kernel))


set_option exponentiation.threshold 5000 in
theorem high_four_cap (hz : 0<z) (hu : z≤625000) : a (8*z)≤2^3000*a z := by
  have h₁ := high_three_cap (by decide : 4≤4) hz (by omega)
  have h₂ := binary_high_cap (by omega : 1≤4*z) (by omega)
  have h₃ := Nat.mul_le_mul_right (a z) (Nat.mul_le_mul h₂ h₁)
  rw [mul_assoc,←mult_eq,←mult_eq,←pow_add] at h₃
  rw [←mul_assoc 2 4,show 2*4=8 by decide] at h₃
  exact h₃

end A211384Track20
#print axioms A211384Track20.high_four_triple
#print axioms A211384Track20.high_four_chain
#print axioms A211384Track20.high_four_far
#print axioms A211384Track20.high_four_cap
