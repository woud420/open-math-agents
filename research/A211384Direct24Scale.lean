import A211384Direct24Anchor

/-!
# Scaling the proposed shift

A rational shift b/h compares the rise to the same endpoint.
Scaling allows the two gcd factors to be supplied by different
nearby multiples. The bound on hT can be sharpened repeatedly.
-/

namespace A211384Direct24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23
variable {b c j h : ℕ}

def weight (d h b : ℕ) :=
  Nat.gcd (M (2*d)) (h*a (2*(d-1))+b) *
    Nat.gcd (M (2*d-1)) (h*a (2*(d-1))+b-h)

theorem scaled (hd : 3≤d) (hu : Bad (2*d)) (h b : ℕ) :
    h*rise d ≡ b [MOD weight d h b] := by
  let U := h*a (2*(d-1))+b
  let F := (M (2*d)).gcd U
  let H := (M (2*d-1)).gcd (U-h)
  have h₀ : F∣M (2*d) := Nat.gcd_dvd_left ..
  have h₁ : H∣M (2*d-1) := Nat.gcd_dvd_left ..
  have h₂ : F∣a (2*d) := h₀.trans (modulus_dvd (by omega))
  have h₃ : F∣U := Nat.gcd_dvd_right ..
  have h₄ : H∣U-h := Nat.gcd_dvd_right ..
  have h₅ : h≤U := by
    unfold U
    have := Nat.le_mul_of_pos_right h (pos _ (show 0<2*(d-1) by omega))
    omega
  have h₆ : h*a (2*d) ≡ U [MOD F*H] := by
    apply combine (((unit_coprime (by omega) hu).of_dvd_left h₀).of_dvd_right h₁)
      ((dvd_mul_of_dvd_right h₂ h).modEq_zero_nat.trans h₃.modEq_zero_nat.symm)
    have h₇ := ((meeting (by omega) hu).2.of_dvd h₁).mul_left h
    rw [mul_one] at h₇
    exact h₇.trans ((Nat.modEq_iff_dvd' h₅).mpr h₄)
  have h₇ := (data hd hu).1
  rw [prior_eq hu,←mult_eq] at h₇
  rw [←h₇,mul_add] at h₆
  exact Nat.ModEq.add_left_cancel' _ h₆

theorem cut (hd : 3≤d) (hu : Bad (2*d)) (hc : rise d≤c)
    (hb : h*c<b+weight d h b) : h*rise d≤b := by
  by_contra! hh
  have h₀ := Nat.le_of_dvd (Nat.sub_pos_of_lt hh)
    ((Nat.modEq_iff_dvd' hh.le).mp (scaled hd hu h b).symm)
  have h₁ := Nat.mul_le_mul_left h hc
  omega

theorem tighten_scaled (hd : 3≤d) (hu : Bad (2*d)) (hc : rise d≤c)
    (hb : h*c<b+weight d h b) (ha : b<h*j) : rise d<j :=
  Nat.lt_of_mul_lt_mul_left ((cut hd hu hc hb).trans_lt ha)

theorem exact_scaled (hd : 3≤d) (hu : Bad (2*d))
    (hb : h*(M (2*d-1)+1)<b+weight d h b)
    (hc : b<h*max 3 (floorGap d)+weight d h b) : h*rise d=b := by
  obtain ⟨_,h₀,h₁,_⟩ := data hd hu
  refine le_antisymm (cut hd hu h₁ hb) ?_
  by_contra! hh
  have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt hh)
    ((Nat.modEq_iff_dvd' hh.le).mp (scaled hd hu h b))
  have h₃ := Nat.mul_le_mul_left h (max_le h₀ (floor_le hd hu))
  omega

end A211384Direct24
#print axioms A211384Direct24.tighten_scaled
#print axioms A211384Direct24.exact_scaled
