import A211384Track22ActualSix

/-!
# Costs on both rows at the last step
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem immediate_cost (hp : 0 < p) (hx : 3 ≤ x) (hu : b ≤ Q p (x-1))
    (he : Q p x < b) :
    (b-Q p x)*a x + a p ≤ b*modulus x := by
  have hi := cost hp hx hu (Nat.le_refl _)
  have := Nat.mul_le_mul_left b (step_le hx)
  rw [Nat.mul_add] at this
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (a x) he.le
  omega

theorem FirstTilt.six_left (h : FirstTilt n z (2*z) (3*z))
    (hu : Q 2 z ≤ Q 2 (3*z-1)) :
    (Q 2 z-Q 2 (3*z))*Q 3 z < Q 2 z*K 3 z ∧
    (Q 3 z-Q 3 (2*z)) < K 3 z := by
  have hz := h.base
  have hh := immediate_cost (by decide : 0 < 2) (by omega) hu h.six_loss.1
  have hp := positive (by decide : 0 < 2)
  have hw := (Nat.lt_add_of_pos_right hp).trans_le hh
  rw [←quot 3 z,←pitch (by decide : 1 < 3) (by omega),←Nat.mul_assoc,←Nat.mul_assoc] at hw
  have hv := Nat.lt_of_mul_lt_mul_right hw
  refine ⟨hv,?_⟩
  rw [Nat.sub_mul,switch_products 2 3 z (by omega),Nat.mul_comm (Q 3 (2*z)),
    ←Nat.mul_sub] at hv
  exact Nat.lt_of_mul_lt_mul_left hv

theorem FirstTilt.six_right (h : FirstTilt n z (2*z) (3*z))
    (hu : Q 3 z ≤ Q 3 (2*z-1)) :
    (Q 3 z-Q 3 (2*z))*Q 2 z < Q 3 z*K 2 z ∧
    (Q 2 z-Q 2 (3*z)) < K 2 z := by
  have hz := h.base
  have hh := immediate_cost (by decide : 0 < 3) (by omega) hu h.six_loss.2
  have hp := positive (by decide : 0 < 3)
  have hw := (Nat.lt_add_of_pos_right hp).trans_le hh
  rw [←quot 2 z,←pitch (by decide : 1 < 2) (by omega),←Nat.mul_assoc,←Nat.mul_assoc] at hw
  have hv := Nat.lt_of_mul_lt_mul_right hw
  refine ⟨hv,?_⟩
  rw [Nat.sub_mul,switch_products 3 2 z (by omega),Nat.mul_comm (Q 2 (3*z)),
    ←Nat.mul_sub] at hv
  exact Nat.lt_of_mul_lt_mul_left hv

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.immediate_cost
#print axioms A211384Rounding.LastFall.FirstTilt.six_left
#print axioms A211384Rounding.LastFall.FirstTilt.six_right
