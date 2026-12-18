import A211384Track20CubicRightSize

/-!
# The cubic bound when U divides S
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
variable {G h W Y F A b c f U S V X : ℕ}
variable {R : ℕ} {σ : ℤ}

namespace Eighth
variable (a : Eighth A U S W G c m R σ)
include a

theorem cubic_right (hw : R≤W) (hs : S=U*V) : W^3<R^7*G := by
  obtain ⟨hu,hs₀,hg⟩ := a.size
  have hr := a.hr
  have ha : 0<A := by have := a.ha;omega
  have hw₀ : 0<W := by have := a.hw;omega
  obtain ⟨q,hq⟩ := a.ht U (by rw [hs];exact dvd_mul_right ..) dvd_rfl
  have h₀ : W<R*U := by
    have h₁ := Nat.le_mul_of_pos_left W (show 0<4*m by have := a.hm;positivity)
    exact h₁.trans_lt a.hu
  have h₁ := a.upper hw hs hq
  have h₂ : W<R^2*V := Nat.lt_of_mul_lt_mul_left (a:=A^2) (by
    have h₃ := Nat.mul_lt_mul_of_pos_right h₁ (show 0<V by
      exact Nat.pos_of_mul_pos_left (show 0<U*V by omega))
    linarith only [a.hs,hs,h₃])
  obtain ⟨i,hi⟩ := a.pa
  obtain ⟨j,hj⟩ := a.ps
  obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show V∣2^j by rw [←hj,hs];exact dvd_mul_left ..)
  rw [a.hg]
  rcases le_total i (l*2) with h|h
  · have h₃ := a.cubic_upper (X:=A) dvd_rfl (by
      rw [hi,hl,←pow_mul];exact pow_dvd_pow _ h) hw hs hq
    have h₄ : U<R^2*A := Nat.lt_of_mul_lt_mul_right (a:=A) (by linarith only [h₃])
    have h₅ := Nat.pow_lt_pow_left h₀ (by decide : 3≠0)
    have h₆ := Nat.mul_le_mul_left (R^3*U) (Nat.pow_le_pow_left h₄.le 2)
    linarith only [h₅,h₆]
  have h₃ := a.cubic_upper (X:=V^2) (by
    rw [hi,hl,←pow_mul];exact pow_dvd_pow _ h) dvd_rfl hw hs hq
  have h₄ := Nat.mul_le_mul h₀.le (Nat.pow_le_pow_left h₂.le 2)
  have h₅ := Nat.mul_lt_mul_of_pos_left h₃ (pow_pos hr 5)
  have h₆ := Nat.le_mul_of_pos_right (R^7*A^2) hu
  linarith only [h₄,h₅,h₆]

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.cubic_right
