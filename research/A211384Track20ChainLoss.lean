import A211384Track20Root

/-!
# Bounding the loss along every power by a common divisor at the penultimate term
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
variable {g L X Y : ℕ}

theorem at_multiple (hd : 2≤d) (hx : 0<x) (hg : g=a d-a (d-1))
    (hh : (a (d-1)).gcd (a x)≤L) (hl : g≤L) :
    a d*a x ≤ L*a (d*x) := by
  have h₀ := corner_floor (by omega : 0<d-1) (by omega : d-1<d) hx
    (le_refl (d*x)) (dvd_mul_left ..)
  have h₁ := increasing (show x<d*x by
    simpa using Nat.mul_lt_mul_of_pos_right (show 1<d by omega) hx)
  have h₂ := Nat.mul_le_mul_right (a (d*x)-a x) hh
  rw [Nat.mul_sub,Nat.mul_sub] at h₂
  have h₃ := Nat.mul_le_mul_right (a x) hl
  rw [hg,Nat.sub_mul] at h₃
  have h₄ := Nat.mul_le_mul_left L h₁.le
  dsimp only at h₀
  omega

theorem all_multiples (hd : 2≤d) (hg : g=a d-a (d-1)) (hl : g≤L)
    (hh : (a (d-1)).gcd (a (d^m))≤L) :
    a d^(m+1) ≤ L^m*a (d^(m+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ := Nat.gcd_dvd_gcd_of_dvd_right (a (d-1))
      (term_dvd (pow_dvd_pow d (Nat.le_succ m)))
    have h₁ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pos _ (by omega : 0<d-1))) h₀
    have h₂ := at_multiple hd (Nat.pow_pos (n:=m+1) (by omega : 0<d)) hg hh hl
    calc
      _ = a d*a d^(m+1) := pow_succ' ..
      _ ≤ a d*(L^m*a (d^(m+1))) := Nat.mul_le_mul_left _ (ih (h₁.trans hh))
      _ = L^m*(a d*a (d^(m+1))) := by ring
      _ ≤ L^m*(L*a (d*d^(m+1))) := Nat.mul_le_mul_left _ h₂
      _ = _ := by rw [←mul_assoc,←pow_succ,←pow_succ' d (m+1)]

theorem twice_loss (hd : 2≤d) (hg : g=a d-a (d-1)) (hl : g≤L)
    (hh : (a (d-1)).gcd (a (d^(m+1)))≤L) :
    a d^(m+2) ≤ g*L^m*a (d^(m+2)) := by
  induction m with
  | zero =>
    have h₀ := Nat.dvd_sub (Nat.gcd_dvd_right (a (d-1)) (a d)) (Nat.gcd_dvd_left ..)
    have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing (by omega : d-1<d))) h₀
    simpa [sq] using at_multiple hd (by omega : 0<d) hg (by omega : (a (d-1)).gcd (a d)≤g) le_rfl
  | succ m ih =>
    have h₀ := Nat.gcd_dvd_gcd_of_dvd_right (a (d-1))
      (term_dvd (pow_dvd_pow d (Nat.le_succ (m+1))))
    have h₁ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pos _ (by omega : 0<d-1))) h₀
    have h₂ := at_multiple hd (Nat.pow_pos (n:=m+2) (by omega : 0<d)) hg hh hl
    calc
      _ = a d*a d^(m+2) := pow_succ' ..
      _ ≤ a d*(g*L^m*a (d^(m+2))) := Nat.mul_le_mul_left _ (ih (h₁.trans hh))
      _ = g*L^m*(a d*a (d^(m+2))) := by ring
      _ ≤ g*L^m*(L*a (d*d^(m+2))) := Nat.mul_le_mul_left _ h₂
      _ = _ := by rw [←mul_assoc,mul_assoc g,←pow_succ,←pow_succ' d (m+2)]

end A211384Track20
#print axioms A211384Track20.at_multiple
#print axioms A211384Track20.all_multiples
#print axioms A211384Track20.twice_loss
