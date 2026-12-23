import A211384Track22RecoverRimFloor

/-!
# Choosing the first equality or strict reversal after the initial equality at twelve
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

structure LateTie (n z x y : ℕ) : Prop where
  base : 1 < z
  left : 2*z ≤ x
  right : 3*z ≤ y
  fit : x*y < (n+1)*z
  contact : a n*a z ≤ a x*a y

theorem LateTie.floor (h : LateTie n z x y) : 6*z ≤ n ∧ 3*x ≤ n ∧ 2*y ≤ n := by
  have hz := h.base
  have hx := h.left
  have hy := h.right
  have h₁ := (Nat.mul_le_mul_left x hy).trans_lt h.fit
  have h₂ := (Nat.mul_le_mul_right y hx).trans_lt h.fit
  rw [←Nat.mul_assoc,Nat.mul_comm x 3] at h₁
  rw [Nat.mul_right_comm 2 z y] at h₂
  have := Nat.lt_of_mul_lt_mul_right h₁
  have := Nat.lt_of_mul_lt_mul_right h₂
  omega

theorem LateTie.initial (h : LateTie n z x y) (hn : n ≤ 12) :
    n=12 ∧ z=2 ∧ x=4 ∧ y=6 ∧ a n*a z = a x*a y := by
  have hz := h.base
  have hx := h.left
  have hy := h.right
  have hl := h.floor
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rw [show n=12 by omega,show z=2 by omega,show x=4 by omega,show y=6 by omega]
  decide +kernel

structure FirstTie (n z x y : ℕ) : Prop extends LateTie n z x y where
  late : 12 < n
  before : ∀ i b u v, 12 < i → i < n → ¬ LateTie i b u v
  last : ∀ b u v, LateTie n b u v → b ≤ z

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.LateTie.floor
#print axioms A211384Rounding.LastFall.LateTie.initial
