import A211384CompositeCross

/-!
# A four-thirds power lower bound across the entire mixed crossing

The exceptional r=4 gives E=X(4X+1) at mp. A divisor E+D of
B=(X−1)(4X−1)² leaves a cofactor b=4X−7−j. It satisfies
bD=jE+16X−1, and b divides (j+3)(j+6)² by reduction of 4B.
Thus X is bounded by a constant times j³ and D is at least jX.
-/

namespace A211384Composite
set_option maxHeartbeats 2100000

variable {X Y b D j : ℕ}

theorem four_cofactor (hx : X=Y+1) (hb : 0<b)
    (he : (X*(4*Y+5)+D)*b=Y*(4*Y+3)^2) (hj : b+j=4*Y-3)
    (hy : 100≤Y) :
    b∣(j+3)*(j+6)^2 ∧ j*X≤D := by
  have h₀ : b+j+3=4*Y := by omega
  have h₁ : b ∣ 4*Y*(4*Y+3)^2 := by
    rw [mul_assoc,←he]
    exact dvd_mul_of_dvd_right (dvd_mul_left ..) _
  have h₂ : 4*Y ≡ j+3 [MOD b] := by
    rw [←h₀,add_assoc]
    exact Nat.add_mod_left _ _
  have h₃ : (4*Y+3)^2 ≡ (j+6)^2 [MOD b] := by
    rw [show j+6=j+3+3 by omega]
    exact (h₂.add_right 3).pow 2
  refine ⟨Nat.modEq_zero_iff_dvd.mp ((h₂.mul h₃).symm.trans h₁.modEq_zero_nat),?_⟩
  have h₄ : D*b+1=j*(X*(4*Y+5))+16*X := by
    rw [hx] at he ⊢
    nlinarith only [he,congrArg ((Y+1)*(4*Y+5)*·) h₀]
  apply Nat.le_of_mul_le_mul_right _ hb
  have h₅ := Nat.mul_le_mul_left (j*X) (show b≤4*Y+5 by omega)
  nlinarith only [h₅,h₄,hx,hy]

theorem four_gap (hx : X=Y+1) (hy : 100≤Y) (hd : 0<D)
    (he : (X*(4*Y+5)+D)*b=Y*(4*Y+3)^2) :
    Y^4 ≤ 250*D^3 := by
  have h₀ : 0<Y := by omega
  have hb : 0<b := Nat.pos_of_mul_pos_left (show 0<(X*(4*Y+5)+D)*b by rw [he];positivity)
  have h₁ : b≤4*Y-3 := by
    by_contra! h
    have h₂ := Nat.mul_le_mul
      (show X*(4*Y+5)≤X*(4*Y+5)+D by omega)
      (show 4*Y-2≤b by omega)
    rw [Nat.mul_sub] at h₂
    have h₃ := Nat.mul_le_mul_left (X*(4*Y+5)) (show 2≤4*Y by omega)
    rw [hx] at he h₂ h₃
    have h₄ := Nat.sub_le_iff_le_add.mp (h₂.trans he.le)
    nlinarith only [h₄,hy]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h₁
  obtain ⟨h₅,h₆⟩ := four_cofactor hx hb he hj.symm hy
  have h₇ := Nat.le_of_dvd (show 0<(j+3)*(j+6)^2 by positivity) h₅
  have hj₀ : 0<j := by
    by_contra! h
    rw [show j=0 by omega] at h₇
    norm_num at h₇
    omega
  have h₈ : Y≤250*j^3 := by
    have h₉ := Nat.mul_le_mul (show j+3≤4*j by omega)
      (Nat.pow_le_pow_left (show j+6≤7*j by omega) 2)
    nlinarith only [h₇,h₉,Nat.le_self_pow (by decide : 3≠0) j,
      show 4*Y=b+j+3 by omega,hy]
  have h₉ : j*Y ≤ D := (Nat.mul_le_mul_left j (show Y≤X by omega)).trans h₆
  nlinarith only [Nat.mul_le_mul_right (Y^3) h₈,Nat.pow_le_pow_left h₉ 3]

end A211384Composite

#print axioms A211384Composite.four_gap
