import A211384Track20EighthLeftSplit

/-!
# Comparing the last two positive residues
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

theorem last_scale (hu : U=S*V) (hq : 1+c^2*m=S*q)
    (ht : q*c^2+2=V*t) (hy : q^2*t+4=A*y)
    (h : R^24*G^3≤W^8) :
    (y^2+8*q)*A^3*W<U := by
  obtain ⟨hu₀,hs₀,hg⟩ := a.size
  have hr := a.hr
  have ha : 0<A := by have := a.ha;omega
  have hw : 0<W := by have := a.hw;omega
  have hc := a.hc
  have hm := a.hm
  have hv := Nat.pos_of_mul_pos_left (show 0<S*V by omega)
  have hq₀ := Nat.pos_of_mul_pos_left (show 0<S*q by omega)
  have ht₀ := Nat.pos_of_mul_pos_left (show 0<V*t by omega)
  obtain ⟨h₀,h₁,_⟩ := a.first_scale hu hq h
  have h₂ : 32*t*W<R^5*A^4 := by
    have h₃ := Nat.mul_le_mul_left q (Nat.pow_le_pow_left a.hl 2)
    have h₄ := Nat.mul_pos hq₀ (pow_pos hc 2)
    have h₅ : V*t≤q*R^2*A^2 := by linarith only [ht,h₃,h₄]
    have h₆ := Nat.mul_le_mul_right (W^2) h₅
    have h₇ := Nat.mul_lt_mul_of_pos_right h₀ (show 0<R^2*A^2 by positivity)
    rw [hu,a.hs] at h₇
    apply Nat.lt_of_mul_lt_mul_right (a:=W*V)
    linarith only [h₆,h₇]
  have h₃ : 2*y*W^5<R^11*A^3*U^2 := by
    have h₄ := Nat.mul_pos (pow_pos hq₀ 2) ht₀
    have h₅ := Nat.mul_le_mul_right (W^5) (show A*y≤5*q^2*t by linarith only [hy,h₄])
    have h₆ := Nat.mul_le_mul (Nat.pow_le_pow_left h₀.le 2) h₂.le
    have h₇ := Nat.mul_pos h₄ (pow_pos hw 5)
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    linarith only [h₅,h₆,h₇]
  have h₄ : 2*y^2*A^3*W<U := by
    have h₅ := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h₃ (by decide : 2≠0))
      (pow_pos ha 3)
    have h₆ := Nat.mul_lt_mul_of_pos_right ((Nat.le_mul_of_pos_left (A^3) (pow_pos hr 7)).trans_lt h₁)
      (show 0<R^22*A^6*U^4 by positivity)
    have h₇ := Nat.mul_le_mul_right (A^6*U^4*W) (Nat.pow_le_pow_right hr (by decide : 22≤24))
    rw [a.hg] at h
    have h₈ := Nat.mul_le_mul_right (U*W) h
    apply Nat.lt_of_mul_lt_mul_right (a:=W^9)
    linarith only [h₅,h₆,h₇,h₈,Nat.zero_le (y^2*W^10*A^3)]
  have h₅ : 16*q*A^3*W<U := by
    have h₆ := Nat.mul_le_mul_right (A^3) (Nat.pow_le_pow_right hr (by decide : 3≤7))
    have h₇ := Nat.mul_lt_mul_of_pos_right (h₆.trans_lt h₁) (show 0<32*q*W by positivity)
    apply Nat.lt_of_mul_lt_mul_left (a:=R^3)
    have h₈ := Nat.zero_le (q*A^3*W*R^3)
    linarith only [h₀,h₇,h₈]
  linarith only [h₄,h₅]

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.last_scale
