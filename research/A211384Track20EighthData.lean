import A211384Track20FifthExponent

/-!
# A signed identity valid on both sides of the half gap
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

def eighthEq (A U S c m : ℕ) (σ : ℤ) : Prop :=
  ((m:ℤ)*S-1)^2+c^2*(m+U) = σ*A*U*c*(m*S-1-U*c^2)

structure Eighth (A U S W G c m R : ℕ) (σ : ℤ) : Prop where
  hr : 0<R
  hw : 2≤W
  ha : 4≤A
  hc : 0<c
  hm : 0< m
  hs : S=A^2*W
  hg : G=A^2*U
  hσ : σ^2=1
  he : eighthEq A U S c m σ
  hl : 4*c≤R*A
  hu : 4*m*W<R*U
  ht : ∀ x, x∣S → x∣U → x∣1+c^2*m
  hd : A*U∣(m*S)^2+(1+c^2*m)+c^2*U+2*m*S*(A*U-1)
  pa : ∃ w : ℕ, A=2^w
  pu : ∃ v : ℕ, U=2^v
  ps : ∃ s : ℕ, S=2^s

namespace Eighth
variable (a : Eighth A U S W G c m R σ)
include a

theorem size : 0<U ∧ 0<S ∧ 0<G := by
  have hu := Nat.pos_of_mul_pos_left (show 0<R*U from (Nat.zero_le _).trans_lt a.hu)
  have h₀ : 0<A := by have := a.ha;omega
  have h₁ : 0<W := by have := a.hw;omega
  exact ⟨hu,by rw [a.hs];positivity,by rw [a.hg];positivity⟩

theorem first : 8*(1+c^2*m)≤R^2*A^2*m ∧
    32*(1+c^2*m)*W<R^3*G := by
  have h₀ := Nat.pow_le_pow_left a.hl 2
  rw [mul_pow,mul_pow] at h₀
  have h₁ := Nat.mul_le_mul_right m h₀
  have h₂ := Nat.mul_pos (pow_pos a.hc 2) a.hm
  have h₃ : 8*(1+c^2*m)≤R^2*A^2*m := by
    rw [mul_assoc (4^2)] at h₁
    omega
  refine ⟨h₃,?_⟩
  rw [a.hg]
  have h₄ := Nat.mul_le_mul_right W h₃
  have h₅ := Nat.mul_lt_mul_of_pos_left a.hu (Nat.mul_pos (pow_pos a.hr 2)
    (pow_pos (by have := a.ha;omega : 0<A) 2))
  linarith only [h₄,h₅]

theorem m_large (hw : R≤W) : 3≤ m := by
  have h₀ : 4<U := Nat.lt_of_mul_lt_mul_left (a:=R) (by
    have h₁ := Nat.le_mul_of_pos_left W a.hm
    linarith only [a.hu,h₁,hw])
  obtain ⟨v,hv⟩ := a.pu
  rw [hv] at h₀
  have hv' := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).lt_iff_lt.mp
    (show 2^2<(2:ℕ)^v from h₀)
  have h₁ : 4∣S := by
    obtain ⟨w,hw'⟩ := a.pa
    have h₂ := a.ha
    rw [hw'] at h₂
    have h₃ := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).le_iff_le.mp
      (show 2^2≤(2:ℕ)^w from h₂)
    rw [a.hs,hw']
    exact dvd_mul_of_dvd_left (dvd_pow (pow_dvd_pow 2 h₃) (by decide : 2≠0)) _
  have h₂ := a.ht 4 h₁ (by rw [hv];exact pow_dvd_pow 2 hv'.le)
  have h₃ := Nat.mod_eq_zero_of_dvd h₂
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod] at h₃
  have h₄ := Nat.mod_lt c (by decide : 0<4)
  by_contra! hh
  interval_cases m <;> interval_cases c%4 <;> norm_num at h₃

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.size
#print axioms A211384Track20.Eighth.first
#print axioms A211384Track20.Eighth.m_large
