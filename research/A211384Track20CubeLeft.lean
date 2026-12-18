import A211384Track20Cube

/-!
# A second large divisor and their least common multiple at the preceding square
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

theorem cubic_left (hd : 2≤d) (hs : d^3≤n)
    (hg : g=a d-a (d-1)) (hg₀ : 2≤g)
    (he : g^3*a n≤a d^3) :
    g^2<(a (d^2-1)).gcd (a d) := by
  have h₀ : 0<d^2-1 := by nlinarith [Nat.sub_add_cancel (by nlinarith : 1≤d^2)]
  have h₁ : d-1∣d^2-1 := by simpa using Nat.sub_dvd_pow_sub_pow d 1 2
  have h₂ : d*(d-1)<d^2-1 := by rw [Nat.mul_sub,mul_one,←sq];omega
  have h₃ := multiple_gap hd h₁ h₂ hg
  have h₄ := corner_floor h₀ (show d^2-1<d^2 by omega) (show 0<d by omega)
    (le_refl (d^2*d)) (dvd_mul_left ..)
  dsimp only at h₄
  have h₅ := increasing.monotone (show d^2*d≤n by rwa [←pow_succ])
  have h₆ := increasing (show d<d^2*d by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1<d^2 by omega) (by omega : 0<d))
  by_contra! h
  have h₇ := Nat.mul_le_mul h (Nat.sub_le_sub_right h₅ (a d))
  rw [Nat.mul_sub,Nat.mul_sub] at h₇
  have h₈ := Nat.mul_le_mul_left (g^2) (h₆.le.trans h₅)
  have h₉ := Nat.mul_le_mul_left g
    (show a (d^2-1)*a d+g^2*a d≤g^2*a n by omega)
  rw [mul_add,←mul_assoc,←mul_assoc,←mul_assoc,←pow_succ' g 2] at h₉
  have h₁₀ := Nat.mul_le_mul_right (a d) h₃
  rw [add_mul,←sq (a d),←pow_succ,←sq g] at h₁₀
  have h₁₁ := Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (show 1<g by omega) (by decide : 2<3))
    (pos _ (by omega : 0<d))
  norm_num only [show (2:ℕ)+1=3 by rfl] at h₁₀ h₉
  omega

theorem square_lcm (hd : 2≤d) (hs : d^3≤n)
    (hg : g=a d-a (d-1)) (hg₀ : 2≤g)
    (he : g^3*a n≤a d^3) :
    (g^2+1)^2 ≤ g*(a (d^2)-a (d^2-1)) := by
  let R := (a (d-1)).gcd (a (d^2))
  let S := (a (d^2-1)).gcd (a d)
  have h₀ := cubic_right hd hs hg hg₀ he
  have h₁ := cubic_left hd hs hg hg₀ he
  have h₂ : d-1∣d^2-1 := by simpa using Nat.sub_dvd_pow_sub_pow d 1 2
  have h₃ := term_dvd (dvd_pow_self d (by decide : 2≠0))
  have h₄ : R.gcd S∣g := by
    rw [hg]
    exact Nat.dvd_sub ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..))
      ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))
  have h₅ : R.lcm S∣a (d^2)-a (d^2-1) :=
    Nat.lcm_dvd (Nat.dvd_sub (Nat.gcd_dvd_right ..) ((Nat.gcd_dvd_left ..).trans (term_dvd h₂)))
      (Nat.dvd_sub ((Nat.gcd_dvd_right ..).trans h₃) (Nat.gcd_dvd_left ..))
  have h₆ := increasing (show d^2-1<d^2 by have := Nat.pow_pos (n:=2) (by omega : 0<d);omega)
  rw [sq (g^2+1)]
  apply (Nat.mul_le_mul (show g^2+1≤R from h₀) (show g^2+1≤S from h₁)).trans
  rw [←Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul (Nat.le_of_dvd (by omega) h₄) (Nat.le_of_dvd (Nat.sub_pos_of_lt h₆) h₅)

end A211384Track20
#print axioms A211384Track20.cubic_left
#print axioms A211384Track20.square_lcm
