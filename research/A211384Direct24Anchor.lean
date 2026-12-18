import A211384Direct23Least

/-!
# Two divisors obtained by shifting the earlier endpoint

Given any proposed total rise b, use the divisors of both final
moduli already present at the pair of trial values A+b, A+b−1.
Their product divides the error in the proposed rise. Its size
alone can give an upper bound even for a much larger odd modulus.
-/

namespace A211384Direct24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23
variable {b c j : ℕ}

def anchor (d b : ℕ) :=
  Nat.gcd (M (2*d)) (a (2*(d-1))+b) *
    Nat.gcd (M (2*d-1)) (a (2*(d-1))+b-1)

theorem shift (hd : 3≤d) (hu : Bad (2*d)) (b : ℕ) :
    rise d ≡ b [MOD anchor d b] := by
  let U := a (2*(d-1))+b
  let F := (M (2*d)).gcd U
  let H := (M (2*d-1)).gcd (U-1)
  have h₀ : F∣M (2*d) := Nat.gcd_dvd_left ..
  have h₁ : H∣M (2*d-1) := Nat.gcd_dvd_left ..
  have h₂ : F∣a (2*d) := h₀.trans (modulus_dvd (by omega))
  have h₃ : F∣U := Nat.gcd_dvd_right ..
  have h₄ : H∣U-1 := Nat.gcd_dvd_right ..
  have h₅ : 1≤U := by unfold U;have := pos _ (show 0<2*(d-1) by omega);omega
  have h₆ : a (2*d) ≡ U [MOD F*H] := by
    apply combine (((unit_coprime (by omega) hu).of_dvd_left h₀).of_dvd_right h₁)
      (h₂.modEq_zero_nat.trans h₃.modEq_zero_nat.symm)
    exact ((meeting (by omega) hu).2.of_dvd h₁).trans ((Nat.modEq_iff_dvd' h₅).mpr h₄)
  have h₇ := (data hd hu).1
  rw [prior_eq hu,←mult_eq] at h₇
  rw [←h₇] at h₆
  exact Nat.ModEq.add_left_cancel' _ h₆

theorem upper (hd : 3≤d) (hu : Bad (2*d))
    (hb : M (2*d-1)+1<b+anchor d b) : rise d≤b := by
  by_contra! h
  have h₀ := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
    ((Nat.modEq_iff_dvd' h.le).mp (shift hd hu b).symm)
  have h₁ := (data hd hu).2.2.1
  omega

theorem lower (hd : 3≤d) (hu : Bad (2*d))
    (hb : b<max 3 (floorGap d)+anchor d b) : b≤rise d := by
  by_contra! h
  have h₀ := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
    ((Nat.modEq_iff_dvd' h.le).mp (shift hd hu b))
  have h₁ := floor_le hd hu
  have h₂ := (data hd hu).2.1
  omega

theorem tighten (hd : 3≤d) (hu : Bad (2*d)) (h₀ : rise d≤c)
    (h₁ : c<b+anchor d b) : rise d≤b := by
  by_contra! h
  have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
    ((Nat.modEq_iff_dvd' h.le).mp (shift hd hu b).symm)
  omega

end A211384Direct24
#print axioms A211384Direct24.upper
#print axioms A211384Direct24.lower
