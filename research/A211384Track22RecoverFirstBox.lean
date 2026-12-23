import A211384Track22RecoverFirstPrior

/-!
# A bounded region for the first contact, including all nonintegral scales
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.box (h : FirstTie n z x y) :
    x < 4*z ∧ y < 9*z := by
  have hz := h.base
  have hx := h.left
  have hy := h.right
  have hn := h.floor
  constructor
  · by_contra! he
    have hi := (Nat.mul_le_mul_right y he).trans_lt h.fit
    rw [Nat.mul_right_comm 4 z y] at hi
    have := Nat.lt_of_mul_lt_mul_right hi
    have hp : a (2*z)*a y ≤ a (2*y)*a z := by
      rcases h.previous hz le_rfl hy (by omega : 2*y < n) (by
        rw [Nat.mul_right_comm,Nat.add_mul,Nat.one_mul];omega) with ht|ht <;> omega
    have hb := h.larger (by omega : z < 2*z) (by omega : 2*(2*z) ≤ x)
      (by omega : 3*(2*z) ≤ 2*y) (by
        rw [Nat.mul_left_comm,Nat.mul_left_comm (n+1)]
        exact Nat.mul_lt_mul_of_pos_left h.fit (by decide))
    have hl := Nat.mul_le_mul_left (a x) hp
    have hu := Nat.mul_lt_mul_of_pos_right hb (positive (show 0 < z by omega))
    rw [Nat.mul_left_comm,←Nat.mul_assoc (a x)] at hl
    rw [Nat.mul_assoc (a n),Nat.mul_left_comm (a n)] at hu
    exact (hl.trans_lt hu).not_ge (Nat.mul_le_mul_left _ h.contact)
  by_contra! he
  have hi := (Nat.mul_le_mul_left x he).trans_lt h.fit
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hi
  have := Nat.lt_of_mul_lt_mul_right hi
  have hp : a x*a (3*z) ≤ a (3*x)*a z := by
    rcases h.previous hz hx le_rfl (by omega : 3*x < n) (by
      rw [Nat.mul_left_comm,←Nat.mul_assoc,Nat.add_mul,Nat.one_mul];omega) with ht|ht <;> omega
  have hb := h.larger (by omega : z < 3*z) (by omega : 2*(3*z) ≤ 3*x)
    (by omega : 3*(3*z) ≤ y) (by
      rw [Nat.mul_assoc,Nat.mul_left_comm (n+1)]
      exact Nat.mul_lt_mul_of_pos_left h.fit (by decide))
  have hl := Nat.mul_le_mul_right (a y) hp
  have hu := Nat.mul_lt_mul_of_pos_right hb (positive (show 0 < z by omega))
  rw [Nat.mul_right_comm,Nat.mul_right_comm (a (3*x))] at hl
  rw [Nat.mul_right_comm (a n)] at hu
  exact (hl.trans_lt hu).not_ge (Nat.mul_le_mul_right _ h.contact)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.box
