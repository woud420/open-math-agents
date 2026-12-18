import A211384Track20CubicParity

/-!
# The complementary bound for S dividing U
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

theorem cubic_left (hw₀ : R≤W) (hu : U=S*V) : W^3<R^7*G := by
  obtain ⟨hu₀,hs₀,hg⟩ := a.size
  have hr := a.hr
  have ha : 0<A := by have := a.ha;omega
  have hw : 0<W := by have := a.hw;omega
  have hc := a.hc
  have hm := a.hm
  have hv := Nat.pos_of_mul_pos_left (show 0<S*V by omega)
  have h₀ := a.ht S dvd_rfl (by rw [hu];exact dvd_mul_right ..)
  obtain ⟨q,hq⟩ := h₀
  have h₁ : 4*m<R*A^2*V := Nat.lt_of_mul_lt_mul_right (a:=W) (by
    have h₂ := a.hu
    rw [hu,a.hs] at h₂
    linarith only [h₂])
  have h₂ : 32*q<R^2*A^2*V := by
    have h₃ := a.first.2
    rw [hq,a.hg,hu] at h₃
    have h₄ := Nat.mul_le_mul_left (32*(S*q)) hw₀
    apply Nat.lt_of_mul_lt_mul_right (a:=S*R)
    linarith only [h₃,h₄]
  have h₃ : W<R^2*V := by
    have h₄ := a.cubic_left_limit hu hq
    have h₅ := Nat.mul_le_mul_right V (Nat.pow_le_pow_left a.hl 2)
    have h₆ := Nat.mul_le_mul_right (A*V) a.hl
    have h₇ := Nat.le_mul_of_pos_left (R*A^2*V) hr
    apply Nat.lt_of_mul_lt_mul_left (a:=A^2)
    linarith only [a.hs,h₁,h₂,h₄,h₅,h₆,h₇,Nat.zero_le (A^2*W)]
  by_cases h : S∣V
  · have h₅ : S^2∣U := by rw [hu,sq];exact Nat.mul_dvd_mul_left _ h
    have h₆ := Nat.le_of_dvd (by positivity) (fifth_left a.hd (show S∣1+c^2*m from ⟨q,hq⟩)
      dvd_rfl h₅ (by positivity))
    have h₇ := Nat.le_of_dvd (by omega) (show S∣1+c^2*m from ⟨q,hq⟩)
    have h₈ : S^2≤6*c^4*m := by
      have h₉ := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hc (by decide : 2≤4))
      have h₁₀ := Nat.le_mul_of_pos_right (c^2) hm
      have h₁₁ := pow_pos hc 2
      linarith only [h₆,h₇,h₉,h₁₀,h₁₁]
    rw [a.hs] at h₈
    have h₉ := Nat.mul_le_mul_right W h₈
    have h₁₀ := Nat.mul_le_mul_right (m*W) (Nat.pow_le_pow_left a.hl 4)
    have h₁₁ := Nat.mul_lt_mul_of_pos_left a.hu (show 0<R^4*A^4 by positivity)
    have h₁₂ : W^3<R^5*U := Nat.lt_of_mul_lt_mul_left (a:=A^4) (by
      linarith only [h₉,h₁₀,h₁₁,Nat.zero_le (c^4*m*W)])
    have h₁₃ : U≤G := by rw [a.hg];exact Nat.le_mul_of_pos_left _ (by positivity)
    exact h₁₂.trans_le (Nat.mul_le_mul (Nat.pow_le_pow_right hr (by decide : 5≤7)) h₁₃)
  have h₄ : W<R^5*A^4 := by
    obtain ⟨j,hj⟩ := a.pu
    obtain ⟨l,_,hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show V∣2^j by rw [←hj,hu];exact dvd_mul_left ..)
    obtain ⟨i,hi⟩ := a.ps
    have h₅ : V∣S := by
      rw [hi,hl] at h ⊢
      exact pow_dvd_pow _ (le_of_not_ge (fun h' => h (pow_dvd_pow _ h')))
    have h₆ := Nat.le_of_dvd (by positivity) (fifth_left a.hd (show S∣1+c^2*m from ⟨q,hq⟩)
      (by rw [hu,sq];exact Nat.mul_dvd_mul_left _ h₅ : U∣S^2) dvd_rfl (by positivity))
    have h₇ := Nat.le_of_dvd (by omega) (show S∣1+c^2*m from ⟨q,hq⟩)
    have h₈ : U≤6*c^4*m := by
      have h₉ := Nat.mul_le_mul_right m (Nat.pow_le_pow_right hc (by decide : 2≤4))
      have h₁₀ := Nat.le_mul_of_pos_right (c^2) hm
      have h₁₁ := pow_pos hc 2
      linarith only [h₆,h₇,h₉,h₁₀,h₁₁]
    have h₉ := Nat.mul_le_mul_right W h₈
    have h₁₀ := Nat.mul_le_mul_right (m*W) (Nat.pow_le_pow_left a.hl 4)
    have h₁₁ := Nat.mul_lt_mul_of_pos_left a.hu (show 0<R^4*A^4 by positivity)
    apply Nat.lt_of_mul_lt_mul_right (a:=U)
    linarith only [h₉,h₁₀,h₁₁,Nat.zero_le (c^4*m*W)]
  rw [a.hg,hu,a.hs]
  have h₅ := Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right _ h₃.le).trans_lt
    (Nat.mul_lt_mul_of_pos_left h₄ (show 0<R^2*V by positivity))) hw
  linarith only [h₅]

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.cubic_left
