import A211384Dual18Strict

/-!
# Iterating the tripling threshold

A tripling threshold at all earlier indices yields exponent 93 for
integer dilations. Inducting on the multiplier avoids a rounding
loss at every step. The final jump at a quotient of two supplies an
additional factor of 2^35.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem tripling_before (he : ¬EitherCross d) (hm : 60000≤ m) (hu : 2*m<d) :
    3^93*a m ≤ a (3*m) := by
  have h : 2^148≤ mult 3 m := le_of_not_gt (fun hv => he (three_first hm hu hv))
  exact (Nat.mul_le_mul_right _ ((by decide : 3^93 ≤ 2^148).trans h)).trans_eq (mult_eq ..).symm

theorem tripling_power (he : ¬EitherCross d) (hm : 60000≤ m) (hp : 0<p) (hu : p*m≤d) :
    (p+1)^93*a m ≤ 3^93*a (p*m) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hh : 3≤p
    · let k := p/3
      have hk : 0<k := by unfold k;omega
      have h₀ := Nat.mul_le_mul_right m (show 3*k≤p by unfold k;omega)
      rw [mul_assoc] at h₀
      have h₁ := (Nat.le_mul_of_pos_left m hk)
      have h₂ := ih k (by unfold k;omega) hk (by omega)
      have h₃ := tripling_before he (hm.trans h₁) (by omega)
      calc
        _ ≤ (3*(k+1))^93*a m := Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (by unfold k;omega) _)
        _ = 3^93*((k+1)^93*a m) := by rw [mul_pow,mul_assoc]
        _ ≤ 3^93*a (3*(k*m)) := Nat.mul_le_mul_left _ (h₂.trans h₃)
        _ ≤ _ := Nat.mul_le_mul_left _ (increasing.monotone h₀)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (increasing.monotone (Nat.le_mul_of_pos_left m hp))

theorem last_jump (he : ¬EitherCross d) (hd : 7≤d) (hv : mult 2 d=2) (hx : x<d) :
    2^35*a x < a d := by
  have h₀ := low_double hd hv
  have h₁ := Nat.mul_le_mul_right (a (d-1)) (prior_big he (by omega : 12000≤d-1) (by omega))
  rw [←mult_eq] at h₁
  have h₂ := increasing (show 2*(d-1)<2*d by omega)
  rw [mult_eq 2 d,hv] at h₂
  have h₃ := increasing.monotone (show x≤d-1 by omega)
  omega

theorem jump_power (he : ¬EitherCross d) (hd : 7≤d) (hv : mult 2 d=2)
    (hm : 60000≤ m) (hp : 0<p) (hu : p*m<d) :
    (p+1)^93*a m < 2^113*a d := by
  have h₁ := tripling_power he hm hp hu.le
  have h₂ := Nat.mul_lt_mul_of_pos_left (last_jump he hd hv hu) (by decide : 0<2^113)
  rw [←mul_assoc] at h₂
  exact h₁.trans_lt ((Nat.mul_le_mul_right _ (by decide : 3^93 ≤ 2^113*2^35)).trans_lt h₂)

end A211384Dual18
#print axioms A211384Dual18.jump_power
