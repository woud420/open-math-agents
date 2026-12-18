import A211384Track20EighthLeftScale

/-!
# A further comparison of the binary scales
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

theorem split_scale (hu : U=S*V) (hq : 1+c^2*m=S*q)
    (h : R^24*G^3≤W^8) : V^2∣S := by
  obtain ⟨hu₀,hs₀,hg⟩ := a.size
  have hr := a.hr
  have ha : 0<A := by have := a.ha;omega
  have hw : 0<W := by have := a.hw;omega
  have hc := a.hc
  have hm := a.hm
  have h₀ : S∣1+c^2*m := ⟨q,hq⟩
  have h₁ := Nat.le_of_dvd (by omega) h₀
  have h₂ : 0<c^4*m+c^2+2*S := by positivity
  have h₃ : c^4*m+c^2+2*S≤6*c^4*m := by
    have h₄ := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hc (by decide : 2≤4))
    have h₅ := Nat.le_mul_of_pos_right (c^2) hm
    have h₆ := pow_pos hc 2
    linarith only [h₁,h₄,h₅,h₆]
  have h₄ : (c^4*m+c^2+2*S)*W<R^5*A^4*U := by
    have h₅ := Nat.mul_le_mul_right W h₃
    have h₆ := Nat.mul_le_mul_right (m*W) (Nat.pow_le_pow_left a.hl 4)
    have h₇ := Nat.mul_lt_mul_of_pos_left a.hu (show 0<R^4*A^4 by positivity)
    linarith only [h₅,h₆,h₇,Nat.zero_le (c^4*m*W)]
  obtain ⟨j,hj⟩ := a.pu
  obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show V∣2^j by rw [←hj,hu];exact dvd_mul_left ..)
  obtain ⟨i,hi⟩ := a.ps
  have h₅ : V∣S := by
    rw [hi,hl]
    by_contra hn
    have h₆ : S∣V := by
      rw [hi,hl]
      exact pow_dvd_pow _ (le_of_not_ge (fun h' => hn (pow_dvd_pow _ h')))
    have h₇ : S^2∣U := by rw [hu,sq];exact Nat.mul_dvd_mul_left _ h₆
    have h₈ := Nat.le_of_dvd h₂ (fifth_left a.hd h₀ dvd_rfl h₇ (by positivity))
    rw [a.hs] at h₈ h₄
    have h₉ := Nat.mul_le_mul_right W h₈
    have h₁₀ : W^3<R^5*U := Nat.lt_of_mul_lt_mul_left (a:=A^4) (by
      linarith only [h₄,h₉])
    have h₁₁ := Nat.pow_lt_pow_left h₁₀ (by decide : 3≠0)
    have h₁₂ := Nat.pow_le_pow_left (show U≤G by rw [a.hg];exact Nat.le_mul_of_pos_left _ (by positivity)) 3
    have h₁₃ := Nat.mul_le_mul (Nat.pow_le_pow_right hr (by decide : 15≤24)) h₁₂
    have h₁₄ := Nat.pow_le_pow_right hw (by decide : 8≤9)
    linarith only [h,h₁₁,h₁₃,h₁₄]
  have h₆ : U∣S^2 := by rw [hu,sq];exact Nat.mul_dvd_mul_left _ h₅
  have h₇ := Nat.le_of_dvd h₂ (fifth_left a.hd h₀ h₆ dvd_rfl (by positivity))
  have h₈ : W<R^5*A^4 := Nat.lt_of_mul_lt_mul_right (a:=U) (by
    linarith only [h₄,Nat.mul_le_mul_right W h₇])
  rw [hi,hl,←pow_mul]
  apply pow_dvd_pow
  by_contra! hn
  have h₉ : A^2*W<V^2 := by
    rw [←a.hs,hi,hl,←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) hn
  have h₁₀ : G=A^4*W*V := by rw [a.hg,hu,a.hs];ring
  have h₁₁ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h₉ (by decide : 3≠0))
    (show 0<R^48*A^24*W^6 by positivity)
  have h₁₂ := Nat.pow_le_pow_left h 2
  rw [h₁₀] at h₁₂
  have h₁₃ := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left h₈ (by decide : 7≠0))
    (pow_pos hw 9)
  have h₁₄ := Nat.mul_le_mul (Nat.pow_le_pow_right hr (by decide : 35≤48))
    (Nat.pow_le_pow_right ha (by decide : 28≤30))
  have h₁₅ := Nat.mul_le_mul_right (W^9) h₁₄
  linarith only [h₁₁,h₁₂,h₁₃,h₁₅]

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.split_scale
