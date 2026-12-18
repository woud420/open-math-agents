import A211384Track20ShortLargeMod

/-!
# Bounding the complementary power by the size of the half gap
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
variable {G W A c U S m : ℕ}

theorem upper_size (hr : 0<r) (hw : 2≤W) (ha : 0<A) (hm : 0< m)
    (hs : S=A^2*W) (hg : G=A^2*U) (hc : c≤r^2*A)
    (hl : m*W<r^3*U) (hd : S≤1+c^2*m ∨ U≤1+c^2*m) :
    W^2<2*r^10*G := by
  by_contra! hh
  have h₀ := Nat.le_mul_of_pos_left W hm
  have h₁ : 2≤U := by
    by_contra! hu
    have h₂ := Nat.mul_le_mul_left (r^3) (show U≤1 by omega)
    rw [mul_one] at h₂
    have h₃ := Nat.pow_lt_pow_left (show W<r^3 by omega) (by decide : 2≠0)
    rw [←pow_mul] at h₃
    have h₄ : 0<U := Nat.pos_of_mul_pos_left (by omega : 0<r^3*U)
    have h₅ := Nat.pow_le_pow_right hr (by decide : 3*2≤10)
    have h₆ := Nat.le_mul_of_pos_right (2*r^10) (show 0<G by rw [hg];positivity)
    omega
  have h₂ : A^2*W<r^3*G := by
    rw [hg,mul_left_comm (r^3)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos ha _)
  have h₃ : c^2*m*W<r^7*G := by
    have h₄ := Nat.pow_le_pow_left hc 2
    calc
      _ ≤ (r^2*A)^2*(m*W) := by rw [mul_assoc];exact Nat.mul_le_mul_right _ h₄
      _ < (r^2*A)^2*(r^3*U) := Nat.mul_lt_mul_of_pos_left hl (by positivity)
      _ = r^7*G := by rw [hg];ring
  rcases hd with hd|hd
  · have h₄ := Nat.mul_le_mul_right W hd
    rw [hs,mul_assoc (A^2),←sq,add_mul,one_mul] at h₄
    have h₅ := Nat.le_mul_of_pos_left (W^2) (pow_pos ha 2)
    have h₆ := Nat.mul_le_mul_right G (Nat.pow_le_pow_right hr (by decide : 7≤10))
    have h₇ : 2*W≤W^2 := by nlinarith
    rw [mul_assoc 2] at hh
    omega
  have h₄ := Nat.mul_le_mul_right W hd
  rw [add_mul,one_mul] at h₄
  have h₅ := Nat.mul_le_mul_right W h₁
  have h₆ : W<2*r^7*A^2 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=U)
    rw [mul_assoc _ _ U,←hg]
    linarith only [h₄,h₅,h₃]
  have h₇ := Nat.mul_lt_mul_of_pos_right h₆ (by omega : 0<W)
  have h₈ := Nat.mul_lt_mul_of_pos_left h₂ (by positivity : 0<2*r^7)
  linarith only [h₇,h₈,hh]

end A211384Track20
#print axioms A211384Track20.upper_size
