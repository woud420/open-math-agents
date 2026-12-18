import A211384Track20EighthExponent

/-!
# Retaining the power of two in the nonzero remainder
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

theorem cubic_upper (hx : X∣A) (hv : X∣V^2) (hw : R≤W) (hs : S=U*V) (hq : 1+c^2*m=U*q) :
    U*X<R^2*A^2 := by
  obtain ⟨hu,hs₀,_⟩ := a.size
  have hc := a.hc
  have hr := a.hr
  have ha := a.ha
  have h₀ : 4*m<U := Nat.lt_of_mul_lt_mul_left (a:=R) (by
    have h₁ := Nat.mul_le_mul_left (4*m) hw
    linarith only [a.hu,h₁])
  have h₁ : q<c^2 := Nat.lt_of_mul_lt_mul_left (a:=U) (by
    have h₂ := Nat.mul_lt_mul_of_pos_right h₀ (pow_pos hc 2)
    have h₃ := Nat.mul_pos (pow_pos hc 2) a.hm
    linarith only [hq,h₂,h₃])
  have h₂ : 4*m*V<R*A^2 := Nat.lt_of_mul_lt_mul_left (a:=U) (by
    have h₃ := Nat.mul_lt_mul_of_pos_left a.hu (pow_pos (by omega : 0<A) 2)
    have h₄ := congrArg (4*m*·) (hs.symm.trans a.hs)
    linarith only [h₃,h₄])
  have h₃ := Nat.pow_le_pow_left a.hl 2
  have h₄ := Nat.mul_le_mul_left A a.hl
  have h₅ := Nat.le_mul_of_pos_left (R*A^2) hr
  have h₆ : 2*m*V+q+c^2+A*c<R^2*A^2 := by
    linarith only [h₁,h₂,h₃,h₄,h₅,Nat.zero_le (c^2)]
  have h₇ := a.nonzero hw hs hq
  have h₈ := a.quotient hs hq
  have h₉ := a.hσ
  have h₁₀ : σ=1 ∨ σ= -1 := by
    have : (σ-1)*(σ+1)=0 := by linarith only [h₉]
    rcases mul_eq_zero.mp this with h|h <;> omega
  have h₁₁ : 0<(U:ℤ) := by exact_mod_cast hu
  have h₁₂ : (2:ℤ)*m*V+q+c^2+A*c<R^2*A^2 := by exact_mod_cast h₆
  have h₁₃ : (X:ℤ)∣((m:ℤ)*V)^2-σ*A*c*(m*V-c^2) := by
    have hx' : (X:ℤ)∣A := by exact_mod_cast hx
    have hv' : (X:ℤ)∣(V:ℤ)^2 := by exact_mod_cast hv
    rw [mul_pow]
    exact dvd_sub (dvd_mul_of_dvd_right hv' _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx' _) _) _)
  obtain ⟨l,hl⟩ := h₁₃
  rw [hl] at h₈ h₇
  have h₁₄ : l≠0 := by intro h;rw [h,mul_zero] at h₇;contradiction
  have h₁₅ : (U:ℤ)*X<R^2*A^2 := by
    rcases lt_or_gt_of_ne h₁₄ with h|h
    · have h₁₆ := mul_le_mul_of_nonneg_left (show l≤ -1 by omega)
        (show 0≤(U:ℤ)*X by positivity)
      rcases h₁₀ with hσ|hσ <;> rw [hσ] at h₈ <;>
        linarith only [h₁₆,h₈,h₁₂,show 0≤(A:ℤ)*c by positivity,show 0≤(m:ℤ)*V by positivity]
    have h₁₆ := mul_le_mul_of_nonneg_left (show 1≤l by omega)
      (show 0≤(U:ℤ)*X by positivity)
    rcases h₁₀ with hσ|hσ <;> rw [hσ] at h₈ <;>
      linarith only [h₁₆,h₈,h₁₂,show 0≤(A:ℤ)*c by positivity,show 0≤(q:ℤ) by positivity,
        show 0≤(c:ℤ)^2 by positivity]
  exact_mod_cast h₁₅

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.cubic_upper
