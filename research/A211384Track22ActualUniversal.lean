import A211384Track22ActualConstraint

/-!
# Charging the entire integer decrease against the modulus
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def dropAt (z y : ℕ) : ℕ := Q 2 z - Q 2 y

theorem FirstTilt.loss_cost (h : FirstTilt n z (2*z) y) (hy : 3*z < y) :
    0 < dropAt z y ∧ dropAt z y * a y + a 2 ≤ Q 2 z*(a y-a (y-1)) := by
  obtain ⟨_,hd,hh,_⟩ := h.binary hy
  have hz := h.base
  have hg := cost (by decide : 0 < 2) (by omega : 3 ≤ y) hh (Nat.le_refl _)
  unfold dropAt
  refine ⟨by omega,?_⟩
  rw [Nat.sub_mul,Nat.mul_sub]
  have := Nat.mul_le_mul_right (a y) hd.le
  omega

theorem FirstTilt.debit (h : FirstTilt n z (2*z) y) (hy : 3*z < y) :
    dropAt z y * a y * a z < (a y-a (y-1)) * a (2*z) ∧
    dropAt z y * a y * a z < modulus y * a (2*z) := by
  have hz := h.base
  have hv := (Nat.lt_add_of_pos_right (positive (by decide : 0 < 2))).trans_le
    (h.loss_cost hy).2
  have hh := Nat.mul_lt_mul_of_pos_right hv (positive (by omega : 0 < z))
  rw [Nat.mul_comm (Q _ _),Nat.mul_assoc _ (Q _ _),quot] at hh
  have := step_le (by omega : 3 ≤ y)
  exact ⟨hh,hh.trans_le (Nat.mul_le_mul_right _ (by omega))⟩

theorem FirstTilt.smaller (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hb : 1 < b) (hl : b ≤ z) (hu : 2*z ≤ 3*b) :
    dropAt z y * a z * a z < modulus y*a b := by
  have hz := h.base
  have hs := h.transfer hy hb hl
  have he := (Nat.mul_le_mul_right (a z) (term_mono hu)).trans_lt hs
  have hi := Nat.mul_le_mul_right (a z) (Nat.mul_le_mul_left (dropAt z y) he.le)
  rw [←Nat.mul_assoc _ (a y),Nat.mul_right_comm _ (a b)] at hi
  have hj := hi.trans_lt (Nat.mul_lt_mul_of_pos_right (h.debit hy).2
    (positive (by omega : 0 < b)))
  rw [Nat.mul_left_comm (dropAt _ _),Nat.mul_assoc,Nat.mul_assoc,
    Nat.mul_comm (modulus y),Nat.mul_assoc] at hj
  rw [Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left hj

theorem FirstTilt.less_jump (h : FirstTilt n z (2*z) y) (hy : 3*z < y) :
    dropAt z y * a z < a y - a (y-1) ∧ dropAt z y * a z < modulus y := by
  have hz := h.base
  have ht := (Nat.mul_le_mul_right (a z)
    (Nat.mul_le_mul_left (dropAt z y) (term_mono (by omega : 2*z ≤ y)))).trans_lt
      (h.debit hy).1
  rw [Nat.mul_right_comm] at ht
  have := Nat.lt_of_mul_lt_mul_right ht
  have := step_le (by omega : 3 ≤ y)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.loss_cost
#print axioms A211384Rounding.LastFall.FirstTilt.debit
#print axioms A211384Rounding.LastFall.FirstTilt.smaller
#print axioms A211384Rounding.LastFall.FirstTilt.less_jump
