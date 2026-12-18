import A211384Track20EighthLeftMod

/-!
# The relative powers of the three factors under a putative small value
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

theorem first_scale (hu : U=S*V) (hq : 1+c^2*m=S*q)
    (h : R^24*G^3≤W^8) :
    32*q*W^2<R^3*U ∧ R^7*A^3<W ∧ A∣V := by
  obtain ⟨hu₀,hs₀,hg⟩ := a.size
  have hr := a.hr
  have ha : 0<A := by have := a.ha;omega
  have hw : 0<W := by have := a.hw;omega
  have h₀ : 32*q*W^2<R^3*U := by
    have h₁ := a.first.2
    rw [hq,a.hs,a.hg] at h₁
    apply Nat.lt_of_mul_lt_mul_left (a:=A^2)
    linarith only [h₁]
  have h₁ : 0<q := Nat.pos_of_mul_pos_left (show 0<S*q by omega)
  have h₂ := Nat.le_mul_of_pos_left (W^2) (show 0<32*q by positivity)
  have h₃ := Nat.pow_lt_pow_left (h₂.trans_lt h₀) (by decide : 3≠0)
  have h₄ := Nat.mul_lt_mul_of_pos_left h₃ (show 0<R^15*A^6 by positivity)
  have h₅ : R^15*A^6<W^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=W^6)
    rw [a.hg] at h
    linarith only [h,h₄]
  have h₆ : R^7*A^3<W := by
    by_contra! hn
    have h₈ := Nat.pow_le_pow_left hn 2
    have h₇ := Nat.le_mul_of_pos_left (R^14*A^6) hr
    linarith only [h₅,h₇,h₈]
  refine ⟨h₀,h₆,?_⟩
  have h₇ : A<V := by
    apply Nat.lt_of_mul_lt_mul_left (a:=R^3*A^2*W)
    have h₈ := Nat.mul_le_mul_right (A^3) (Nat.pow_le_pow_right hr (by decide : 3≤7))
    have h₉ := Nat.mul_lt_mul_of_pos_right (h₈.trans_lt h₆) hw
    rw [hu,a.hs] at h₀
    linarith only [h₉,h₂,h₀]
  obtain ⟨i,hi⟩ := a.pa
  obtain ⟨j,hj⟩ := a.pu
  obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show V∣2^j by rw [←hj,hu];exact dvd_mul_left ..)
  rw [hi,hl] at h₇ ⊢
  exact pow_dvd_pow _ ((pow_right_strictMono₀ (by decide : 1<(2:ℕ))).lt_iff_lt.mp h₇).le

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.first_scale
