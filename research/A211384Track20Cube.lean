import A211384Track20StrictChain

/-!
# Two common divisors at the square under the cubic comparison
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
variable {g L X Y R S A I : ℕ}

theorem cubic_right (hd : 2≤d) (hs : d^3≤n)
    (hg : g=a d-a (d-1)) (hg₀ : 2≤g)
    (he : g^3*a n≤a d^3) :
    g^2<(a (d-1)).gcd (a (d^2)) := by
  by_contra! hh
  have h := boundary (m:=1) hd hs hg (by nlinarith : g≤g^2) hh he
    (by rw [pow_one])
  omega


theorem multiple_gap (hd : 2≤d) (hy : d-1∣x)
    (ht : d*(d-1)<x) (hg : g=a d-a (d-1)) :
    a d*a d≤g*a x+g*g := by
  have h₀ := increasing (show d-1<d by omega)
  have h₁ := increasing ht
  have h₂ := Nat.dvd_sub (term_dvd hy) (term_dvd (dvd_mul_left (d-1) d))
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁) h₂
  have h₄ := Nat.gcd_dvd_right (a (d-1)) (a d)
  have h₅ := Nat.dvd_sub h₄ (Nat.gcd_dvd_left ..)
  have h₆ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) h₅
  have h₇ := Nat.le_of_dvd (pos _ (Nat.mul_pos (by omega : 0<d) (by omega : 0<d-1)))
    (Nat.lcm_dvd (term_dvd (dvd_mul_left (d-1) d)) (term_dvd (dvd_mul_right d (d-1))))
  have h₈ := Nat.mul_le_mul h₆ h₇
  rw [Nat.gcd_mul_lcm,←hg,mul_comm (a (d-1))] at h₈
  have h₉ := Nat.mul_le_mul_left g (show a (d*(d-1))+a (d-1)≤a x by omega)
  rw [mul_add] at h₉
  have h₁₀ : a d*a d=a d*a (d-1)+g*a (d-1)+g*g := by
    rw [show a d=a (d-1)+g by omega]
    ring
  omega

end A211384Track20
#print axioms A211384Track20.cubic_right
#print axioms A211384Track20.multiple_gap
