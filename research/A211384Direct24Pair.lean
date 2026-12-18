import A211384Direct24Cancel

/-!
# Descent from distinct upper and lower trial shifts

A lower trial b and an upper trial c need only locate the rise
inside the open interval (L−D,L+D), where D=gcd(L,M(2d)).
Then D divides both L and the rise, so the rise is exactly L.
The missing factor of M(2d) in L must divide Y+1.
-/

namespace A211384Direct24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23
variable {b c h D : ℕ}

def joint (d : ℕ) := (mult 2 (d-1)).gcd (M (2*d))

theorem force (hd : 3≤d) (hu : Bad (2*d))
    (h₀ : b<max 3 (floorGap d)+anchor d b)
    (h₁ : M (2*d-1)+1<c+anchor d c)
    (h₂ : mult 2 (d-1)<b+joint d) (h₃ : c< mult 2 (d-1)+joint d) :
    rise d=mult 2 (d-1) := by
  have h₄ := lower hd hu h₀
  have h₅ := upper hd hu h₁
  have h₆ : joint d∣mult 2 (d-1) := Nat.gcd_dvd_left ..
  have h₇ : joint d∣a (2*(d-1)) := by
    rw [mult_eq]
    exact dvd_mul_of_dvd_left h₆ _
  have h₈ : joint d∣rise d := by
    rw [rise,←hu.2.2.2.2]
    exact Nat.dvd_sub ((Nat.gcd_dvd_right ..).trans (modulus_dvd (by omega))) h₇
  rcases lt_trichotomy (rise d) (mult 2 (d-1)) with h|h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₆ h₈)
    omega
  · exact h
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h₈ h₆)
  omega

theorem unit_missing (hd : 3≤d) (hu : Bad (2*d)) (ht : rise d=mult 2 (d-1)) :
    missing (M (2*d)) (mult 2 (d-1))∣a (d-1)+1 := by
  have h₀ := (data hd hu).1
  rw [prior_eq hu,mult_eq 2 (d-1),ht,←mul_add_one,←mult_eq] at h₀
  apply (lift_iff (modulus_pos (show 3≤2*d by omega))).mp
  rw [h₀]
  exact modulus_dvd (by omega)

theorem split_descent (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (h₀ : b<max 3 (floorGap d)+anchor d b)
    (h₁ : M (2*d-1)+1<c+anchor d c)
    (h₂ : mult 2 (d-1)<b+joint d) (h₃ : c< mult 2 (d-1)+joint d)
    (hg : Nat.gcd (a d) (missing (mult 2 (d-1)) (stride 2 d))≤a d/M d) :
    Bad d ∧ Earlier (2*d) ∧ mult 2 d=mult 2 (d-1) ∧
      3∣mult 2 (d-1) ∧ Fits d (M (2*d-1)) (mult 2 (d-1)) 0 :=
  stripped hd hn hu (force (by omega) hu h₀ h₁ h₂ h₃) hg

theorem single_descent (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (hj : M (2*d-1)+1< mult 2 (d-1)+anchor d (mult 2 (d-1)))
    (hw : 2*mult 2 (d-1)≤M (2*d-1)+1)
    (hg : Nat.gcd (a d) (missing (mult 2 (d-1)) (stride 2 d))≤a d/M d) :
    Bad d ∧ Earlier (2*d) ∧ mult 2 d=mult 2 (d-1) ∧
      3∣mult 2 (d-1) ∧ Fits d (M (2*d-1)) (mult 2 (d-1)) 0 :=
  stripped hd hn hu (le_antisymm (upper (by omega) hu hj)
    (lower (by omega) hu (by omega))) hg

end A211384Direct24
#print axioms A211384Direct24.single_descent
#print axioms A211384Direct24.split_descent
