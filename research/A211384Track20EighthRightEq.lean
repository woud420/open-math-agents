import A211384Track20EighthData

/-!
# Removing the zero remainder when U divides S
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

theorem quotient (hs : S=U*V) (hq : 1+c^2*m=U*q) :
    (U:ℤ)*((m*V)^2-σ*A*c*(m*V-c^2))=2*m*V-q-c^2-σ*A*c := by
  have h₀ := a.he
  unfold eighthEq at h₀
  rw [hs] at h₀
  have h₁ := congrArg (fun i : ℕ => (i:ℤ)) hq
  push_cast at h₀ h₁
  apply mul_left_cancel₀ (show (U:ℤ)≠0 by exact_mod_cast a.size.1.ne')
  linear_combination h₀ - h₁

theorem nonzero (hw : R≤W) (hs : S=U*V) (hq : 1+c^2*m=U*q) :
    ((m:ℤ)*V)^2-σ*A*c*(m*V-c^2)≠0 := by
  have h₀ : 4*m<U := Nat.lt_of_mul_lt_mul_left (a:=R) (by
    have h₁ := Nat.mul_le_mul_left (4*m) hw
    linarith only [a.hu,h₁])
  have h₁ : 0<q := Nat.pos_of_mul_pos_left (show 0<U*q by omega)
  have h₂ : q<c^2 := Nat.lt_of_mul_lt_mul_left (a:=U) (by
    have h₃ := Nat.mul_lt_mul_of_pos_right h₀ (pow_pos a.hc 2)
    have h₄ := Nat.mul_pos (pow_pos a.hc 2) a.hm
    linarith only [hq,h₃,h₄])
  intro h
  have h₃ := a.quotient hs hq
  rw [h, mul_zero] at h₃
  have h₄ := congrArg (fun i : ℤ => (i:ZMod c)) h
  have h₅ := congrArg (fun i : ℤ => (i:ZMod c)) h₃
  have h₆ := congrArg (fun i : ℕ => (i:ZMod c)) hq
  push_cast at h₄ h₅ h₆
  simp only [ZMod.natCast_self,zero_pow (by decide : 2≠0),zero_mul,mul_zero,
    sub_zero,add_zero] at h₄ h₅ h₆
  have h₇ : (q:ZMod c)^2=0 := by
    rw [←sub_eq_zero.mp h₅.symm,mul_assoc,mul_pow,h₄,mul_zero]
  have h₈ : (1:ZMod c)=0 := by
    rw [←one_pow (M:=ZMod c) 2,h₆,mul_pow,h₇,mul_zero]
  have h₉ : c∣1 := (ZMod.natCast_eq_zero_iff ..).mp (by rw [Nat.cast_one];exact h₈)
  rw [Nat.eq_one_of_dvd_one h₉] at h₂
  omega

end Eighth

end A211384Track20
#print axioms A211384Track20.Eighth.quotient
#print axioms A211384Track20.Eighth.nonzero
