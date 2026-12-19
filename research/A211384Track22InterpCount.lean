import A211384Track22InterpGain

/-!
# Eliminating the base jump from the count of available multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem interp_count {a₀ U R X Y : Nat} (hj : 0<j) (hm : 0<m)
    (hb : a₀*X≤U*Y) (hs : m*U≤(j+1)*R)
    (hr : j*(2*v*(Y+2))<m*X) (ha : j*(z-2)<v*((z-2)+2*(j+1)))
    (hp : 0<a₀) :
    a₀*v<R ∧ (a₀*U<2*R^2 ∨ a₀*(z-4)<4*R) := by
  have h₁ : j*(2*v*Y)<m*X :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) hr
  have h₂ := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₁ hp)
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left m hb)
  rw [←Nat.mul_assoc j,←Nat.mul_assoc a₀,←Nat.mul_assoc m] at h₂
  have h₃ := Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right h₂) hs
  have h₄ : a₀*v<R := by
    apply Nat.lt_of_mul_lt_mul_left (a:=j*2)
    rw [show j*2*(a₀*v)=a₀*(j*(2*v)) by ac_rfl]
    exact Nat.lt_of_lt_of_le h₃ (Nat.mul_le_mul_right R (by omega))
  refine ⟨h₄,?_⟩
  rcases step_half_count ha with h|h
  · left
    have h₅ := Nat.le_trans (Nat.le_mul_of_pos_left U hm)
      (Nat.le_trans hs (Nat.mul_le_mul_right R (by omega : j+1≤2*v)))
    have h₆ := Nat.mul_lt_mul_of_pos_right h₄ (by omega : 0<R)
    rw [Nat.pow_two]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a₀ h₅)
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
      (Nat.mul_lt_mul_of_pos_left h₆ (by decide : 0<2))
  right
  have h₅ := Nat.mul_le_mul_left a₀ (by omega : z-4≤4*v)
  rw [Nat.mul_left_comm] at h₅
  omega

end A211384Rounding
#print axioms A211384Rounding.interp_count
