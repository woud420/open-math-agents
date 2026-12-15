import A211384EdgeHalfGrowth

/-!
# An effective fourth-scale lower bound from certified doubling intervals
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {n k p q : ℕ}

theorem forty_three (hn : 200 ≤ n) (hu : n ≤ 2^128) :
    43*a n ≤ a (4*n) := by
  have h₀ := half_growth (show 400 ≤ 2*n by omega) (by norm_num at hu ⊢;omega)
  rw [show (2*n+1)/2=n by omega,show 2*(2*n)=4*n by omega] at h₀
  have h₁ := A211384Prong.double_le (show 0<n by omega)
  have h₂ := pos n (by omega)
  have h₃ : 42*a n < a (4*n) := by omega
  rw [mult_eq 4 n] at h₃ ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h₃)

theorem iterate_four (hn : 200 ≤ n) (hu : 4^k*n ≤ 2^128) :
    43^k*a n ≤ a (4^k*n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hu
    have h₀ : 4^k*n ≤ 2^128 := by omega
    have h₁ : 200 ≤ 4^k*n := hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
    rw [pow_succ',pow_succ' 4,mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih h₀)).trans (forty_three h₁ h₀)

def coeff (p : ℕ) :=
  if 64 ≤ p then 43^3*(p/64)
  else if 16 ≤ p then 43^2*(p/16)
  else if 4 ≤ p then 43*(p/4)
  else p

theorem coeff_bound (hq : 200 ≤ q) (hl : p*q ≤ 2^128) :
    coeff p*a q ≤ a (p*q) := by
  have h (k : ℕ) (hk : 4^k ≤ p) : 43^k*(p/4^k)*a q ≤ a (p*q) := by
    have h₀ : 0 < p/4^k := Nat.div_pos hk (by positivity)
    have h₁ : 4^k*(p/4^k*q) ≤ p*q := by
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_div_le ..)
    have h₂ := iterate_four (hq.trans (Nat.le_mul_of_pos_left _ h₀)) (h₁.trans hl)
    have h₃ := Nat.mul_le_mul_right (a q) (mult_lower (show 0 < q by omega) (p/4^k))
    rw [←mult_eq] at h₃
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ h₃).trans (h₂.trans (increasing.monotone h₁))
  unfold coeff
  split
  · exact h 3 (by norm_num;omega)
  split
  · exact h 2 (by norm_num;omega)
  split
  · exact h 1 (by norm_num;omega)
  rw [mult_eq]
  exact Nat.mul_le_mul_right _ (mult_lower (by omega) p)

theorem small_coeff : ∀ i : Fin 120, 4 ≤ i.val → a i.val < coeff i.val := by
  have h : ∀ i : Fin 120, 4 ≤ i.val → table5 i.val < coeff i.val := by decide +kernel
  intro i hi
  have hh := h i hi
  rw [table_eq _ (by omega) (by omega)] at hh
  exact hh

end A211384Edge
#print axioms A211384Edge.forty_three
#print axioms A211384Edge.iterate_four
#print axioms A211384Edge.coeff_bound
#print axioms A211384Edge.small_coeff
