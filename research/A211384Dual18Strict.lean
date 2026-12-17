import A211384Dual18Extra
import A211384Dual18Strong

/-!
# The quadratic comparison fails for every nontrivial factor

At the first quotient below four, provided its value is two,
the comparison is strict in the other direction simultaneously
at all divisors. This includes the small factors 2, 3 and 5.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem strict_large (hl : FirstLow (p*m)) (hv : mult 2 (p*m)=2) (hp : 11≤p) :
    2*p^2 < mult p m := by
  have h := (power_two_targets hl (by omega)).1
  rw [hv] at h
  by_contra! hy
  have hh := h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hy) 5)
  rw [show (2*(2*p^2))^5 = 4^5*p^10 by ring,
    show p^13=p^3*p^10 by ring] at hh
  have hh' := Nat.le_of_mul_le_mul_right hh (by positivity)
  exact (not_le_of_gt ((by decide : 4^5 < 11^3).trans_le (Nat.pow_le_pow_left hp _))) hh'

private theorem strict_small (hl : FirstLow (p*m)) (hp : 2≤p) (hp' : p≤10) :
    (4*p^2)*a m < a (2*(p*m)) := by
  have hd := hl.large
  have hm : 600≤ m := by have := Nat.mul_le_mul_right m hp'; omega
  have h := Nat.mul_le_mul_right m hp
  by_cases h₂ : p≤2
  · have hs := A211384Edge18.short_growth hm (by omega) hl le_rfl
    have hx : 4*p^2 ≤ 28 := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₂ 2)).trans (by decide)
    exact (Nat.mul_le_mul_right _ hx).trans_lt hs
  by_cases h₃ : p≤3
  · have h' := Nat.mul_le_mul_right m (show 3≤p by omega)
    have hs := sixfold42 hl hm (by omega) le_rfl
    have hx : 4*p^2 ≤ 42 := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ 2)).trans (by decide)
    exact (Nat.mul_le_mul_right _ hx).trans_lt hs
  by_cases h₅ : p≤5
  · have h' := Nat.mul_le_mul_right m (show 4≤p by omega)
    have h₄ := Nat.mul_le_mul_right (a m) (before_low hl (by omega : 8≤ m) (by omega))
    rw [←mult_eq] at h₄
    have hs := A211384Edge18.short_growth (m:=2*m) (by omega) (by omega) hl le_rfl
    have hx : 4*p^2 ≤ 112 := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₅ 2)).trans (by decide)
    exact (Nat.mul_le_mul_right _ hx).trans_lt (by omega)
  by_cases h₆ : p≤6
  · have h' := Nat.mul_le_mul_right m (show 6≤p by omega)
    have h₄ := short_six hl hm (by omega : 3*m≤2*(p*m)) (by omega)
    have hs := A211384Edge18.short_growth (m:=3*m) (by omega) (by omega) hl le_rfl
    have hx : 4*p^2 ≤ 168 := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₆ 2)).trans (by decide)
    exact (Nat.mul_le_mul_right _ hx).trans_lt (by omega)
  have h' := Nat.mul_le_mul_right m (show 7≤p by omega)
  have hs := A211384Edge18.growth13 hl hm (by omega)
  have hx : 4*p^2 ≤ 784 := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp' 2)).trans (by decide)
  exact (Nat.mul_le_mul_right _ hx).trans_lt (hs.trans_le (increasing.monotone (by omega)))

theorem strict_all (hl : FirstLow (p*m)) (hv : mult 2 (p*m)=2) (hp : 2≤p) :
    2*p^2 < mult p m := by
  by_cases h : 11≤p
  · exact strict_large hl hv h
  have h₀ := strict_small hl hp (by omega)
  rw [mult_eq 2 (p*m),hv,mult_eq p m,←mul_assoc 2 (mult p m)] at h₀
  have h₁ := Nat.lt_of_mul_lt_mul_right h₀
  omega

theorem strict_divisor (hl : FirstLow d) (hv : mult 2 d=2) (hp : 2≤p) (h : p∣d) :
    2*p^2 < mult p (d/p) := by
  have h₀ := Nat.mul_div_cancel' h
  exact strict_all (h₀.symm ▸ hl : FirstLow (p*(d/p))) (by rwa [h₀]) hp

end A211384Dual18
#print axioms A211384Dual18.strict_all
#print axioms A211384Dual18.strict_divisor
