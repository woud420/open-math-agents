import A211384Track20FifthMod

/-!
# Two reductions of the full congruence
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 1800000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {G h W Y F A b c f U S V X : ℕ}

theorem fifth_left (hd : A*U∣(m*S)^2+(1+c^2*m)+c^2*U+2*m*S*(A*U-1))
    (ht : S∣1+c^2*m) (hs : X∣S^2) (hu : X∣U) (ha : 0<A*U) :
    X∣c^4*m+c^2+2*S := by
  have h₀ : X∣S*(1+c^2*m) := hs.trans (by rw [sq];exact Nat.mul_dvd_mul_left _ ht)
  have h₁ : X∣(m*S)^2 := by rw [mul_pow];exact dvd_mul_of_dvd_right hs _
  have h₂ := (hu.trans (dvd_mul_left ..)).trans hd
  have h₃ := (ZMod.natCast_eq_zero_iff ..).mpr h₂
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ha] at h₃
  have h₄ := (ZMod.natCast_eq_zero_iff ..).mpr hu
  have h₅ := (ZMod.natCast_eq_zero_iff ..).mpr h₁
  have h₆ := (ZMod.natCast_eq_zero_iff ..).mpr h₀
  rw [Nat.cast_add,Nat.cast_add,h₅,Nat.cast_mul,h₄,Nat.cast_mul A U,h₄] at h₃
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast at h₃ h₆ ⊢
  linear_combination c^2 * h₃ + 2 * h₆

theorem fifth_right (hd : A*U∣(m*S)^2+(1+c^2*m)+c^2*U+2*m*S*(A*U-1))
    (ht : 1+c^2*m=U*q) (hs : S=U*V) (hx : X∣A) (hv : X∣V) (hu : X∣U)
    (hu' : 0<U) (hm : 1< m*q) : X< m*q := by
  have h₀ : A∣U*m^2*V^2+q+c^2+2*m*V*(A*U-1) := by
    apply (Nat.mul_dvd_mul_iff_left hu').mp
    rw [mul_comm U A,show U*(U*m^2*V^2+q+c^2+2*m*V*(A*U-1))=
      (m*S)^2+(1+c^2*m)+c^2*U+2*m*S*(A*U-1) by rw [ht,hs];ring]
    exact hd
  have h₁ : X∣q+c^2 := by
    rw [add_assoc _ q] at h₀
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu (m^2)) (V^2))).mp
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _)).mp
      (hx.trans h₀)
  have h₂ := dvd_mul_of_dvd_left h₁ m
  have h₃ : X∣1+c^2*m := by rw [ht];exact dvd_mul_of_dvd_left hu _
  rw [add_mul,mul_comm q,show m*q+c^2*m=(m*q-1)+(1+c^2*m) by omega] at h₂
  have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt hm) ((Nat.dvd_add_left h₃).mp h₂)
  omega

end A211384Track20
#print axioms A211384Track20.fifth_left
#print axioms A211384Track20.fifth_right
