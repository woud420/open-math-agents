import A211384Track22FinitePowerCubeTests

/-!
# An interval excluded for the jump at Φ

If the two coefficients differ then D>X+Q_p(p).
Otherwise bD=X²−1, so D=X+1 or D−X is at least
the positive root of h²+h=X+1.
-/

namespace A211384Rounding.PowerLoss

variable {p X b v D Z T : ℕ}

theorem cube_dichotomy (hx : 1 < X) (hle : b ≤ v)
    (hv : v < X) (hz : T*X < Z) (he : b*D+1=X^2+(v-b)*Z) :
    (X+T < D ∧ b < v) ∨ (b = v ∧ b*D+1=X^2) := by
  rcases hle.eq_or_lt with h|h
  · rw [h,Nat.sub_self,Nat.zero_mul,Nat.add_zero] at he
    exact .inr ⟨h,by rwa [h]⟩
  refine .inl ⟨?_,h⟩
  have h₁ := Nat.le_mul_of_pos_left Z (show 0 < v-b by omega)
  rw [sq] at he
  rw [Nat.mul_comm T] at hz
  have h₃ : 0 < D := by
    have := Nat.le_mul_of_pos_left X (by omega : 0 < X)
    by_contra! h'
    rw [show D = 0 by omega,Nat.mul_zero] at he
    omega
  have h₄ := Nat.mul_lt_mul_of_pos_right (show b < X by omega) h₃
  exact Nat.lt_of_mul_lt_mul_left (show X*(X+T) < X*D by rw [Nat.mul_add];omega)

theorem cube_factors (hx : 1 < X) (hb : 0 < b) (hl : b < X) (he : b*D+1 = X^2) :
    X < D ∧ (D=X+1 ∧ b=X-1 ∨ X < (D-X)^2+(D-X)) := by
  have hr := Nat.mul_le_mul_right X (show b+1 ≤ X by omega)
  rw [Nat.add_mul,Nat.one_mul] at hr
  rw [sq] at he
  have hd := Nat.lt_of_mul_lt_mul_left (show b*X < b*D by omega)
  refine ⟨hd,?_⟩
  have hl' : b*(X+(X-b))+(X-b)^2 = X*X := by
    generalize heq : X-b = y
    rw [show X = b+y by omega];ring
  have ha : 1 ≤ (X-b)^2 := Nat.one_le_pow _ _ (by omega)
  have h₁ := Nat.le_of_mul_le_mul_left (show b*(X+(X-b)) ≤ b*D by omega) hb
  by_cases h : b=X-1
  · have h₂ := Nat.eq_of_mul_eq_mul_left hb (show b*D=b*(X+1) by
      rw [Nat.mul_add,Nat.mul_one,show b*X=X*X-X by rw [h,Nat.sub_one_mul]]
      omega)
    exact .inl ⟨h₂,h⟩
  have h₂ := Nat.pow_lt_pow_left (by omega : 1 < X-b) (by decide : 2 ≠ 0)
  rw [one_pow] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_left (show b*(X+(X-b)) < b*D by omega)
  have h₄ := Nat.mul_le_mul_left b h₃
  rw [Nat.mul_succ] at h₄
  have h₅ := Nat.pow_le_pow_left (show X-b ≤ D-X by omega) 2
  exact .inr (by omega)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_factors
