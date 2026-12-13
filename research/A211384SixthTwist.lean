import A211384SixthCube

/-!
# Necessary coefficient obstructions at the sixth-power scale

A common multiplier turns both equations into square equations if AB is
a square, and into cube equations if A²B is a cube. The descent bounds
exclude both possibilities for small coefficients.
-/

namespace A211384Sixth

set_option maxHeartbeats 1500000

theorem sizes {H X : ℕ} (hh : 3456 ≤ H) (hl : X^32 < H^100) (hr : H^100 < X^35) :
    3*H^2 ≤ X ∧ X < H^4 := by
  have hp : 1 < H := by omega
  constructor
  · by_contra! he
    have h : (3:ℕ)^7 ≤ H^6 := by
      calc
        _ ≤ (3456:ℕ)^6 := by decide
        _ ≤ H^6 := Nat.pow_le_pow_left hh _
    have h' : (3*H^2)^35 ≤ H^100 := by
      rw [mul_pow,← pow_mul,show 35=7*5 by decide,pow_mul 3]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 5))
        (by rw [← pow_mul,← pow_add])
    exact hr.not_ge (le_trans (Nat.pow_le_pow_left he.le _) h')
  · by_contra! he
    have h := Nat.pow_le_pow_left he 32
    rw [← pow_mul] at h
    exact hl.not_ge ((Nat.pow_le_pow_right hp.le (by decide : 100 ≤ 4*32)).trans h)

theorem obstruction {A B H X Y N C F : ℕ}
    (hx : X=Y+1) (hh : 3456 ≤ H) (hl : X^32 < H^100) (hr : H^100 < X^35)
    (ha : 0<A) (hb : 0<B) (hn : 0<N) (hn' : N ≤ A*B) (hs : (A*B)^10 < H)
    (hu : N*(Y*H+1)=(H-1)*A*C^6) (hv : N*(X*H+1)=(H+1)*B*F^6) :
    (∀ t : ℕ, A*B ≠ t^2) ∧ (∀ t : ℕ, A^2*B ≠ t^3) := by
  obtain ⟨hl',hr'⟩ := sizes hh hl hr
  have h₀ : 1 < H := by omega
  have h₁ : 0 < A*B := Nat.mul_pos ha hb
  have h₂ : A ≤ A*B := Nat.le_mul_of_pos_right _ hb
  have h₃ : H ≤ Y+1 := by nlinarith only [hx,hl',h₀]
  subst X
  constructor
  · intro t ht
    have hm : (N*A)^2 < H := by
      refine lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul hn' h₂) 2) ?_
      rw [← sq,← pow_mul]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right h₁ (by decide)) hs
    obtain he|he := scaled (N:=N*A) (C:=A*C^3) (D:=t*F^3) h₀ (by positivity)
      (Y:=Y) (by rw [mul_right_comm,hu]; ring)
      (by rw [mul_right_comm,hv,mul_pow,← ht]; ring)
    · omega
    exact hm.not_gt he
  · intro t ht
    have hm : N*A^2 < H := by
      refine lt_of_le_of_lt (Nat.mul_le_mul hn' (Nat.pow_le_pow_left h₂ 2)) ?_
      rw [← pow_succ']
      exact lt_of_le_of_lt (Nat.pow_le_pow_right h₁ (by decide)) hs
    obtain he|he|he := cube (N:=N*A^2) (C:=A*C^2) (D:=t*F^2) h₀ (by positivity) h₃
      (by rw [mul_right_comm,hu]; ring)
      (by rw [mul_right_comm,hv,mul_pow,← ht]; ring)
    · omega
    · omega
    have h := Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul hh hm.le) hr' (by positivity)
    rw [← sq,← pow_add] at h
    exact he.not_gt h

end A211384Sixth
