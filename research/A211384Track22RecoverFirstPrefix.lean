import A211384Track22RecoverFirstMargin

/-!
# Every earlier integral scale gains at least one quotient level
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.lower (h : FirstTie n z x y)
    (hp : 2 ≤ p) (hz : 2 < b) (ht : 3*b ≤ t) (hn : p*t < n) :
    Q p b + 1 ≤ Q p t := by
  have he := (h.previous (by omega : 1 < b) (Nat.mul_le_mul_right b hp) ht hn
    (by rw [Nat.mul_right_comm,Nat.add_mul,Nat.one_mul];omega)).resolve_right (by omega)
  rw [←quot p b,←quot p t,Nat.mul_right_comm (Q p b)] at he
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right he)

theorem FirstTie.lower_odd (h : FirstTie n z x y)
    (hp : 3 ≤ p) (hz : 2 < b) (ht : 2*b ≤ t) (hn : p*t < n) :
    Q p b + 1 ≤ Q p t := by
  have he := (h.previous (by omega : 1 < b) ht (Nat.mul_le_mul_right b hp) hn
    (by rw [Nat.mul_left_comm,←Nat.mul_assoc,Nat.add_mul,Nat.one_mul];omega)).resolve_right
    (by omega)
  rw [←quot p b,←quot p t,Nat.mul_left_comm,Nat.mul_assoc] at he
  exact Nat.lt_of_mul_lt_mul_right he

theorem FirstTie.remainder (h : FirstTie n z x y)
    (hp : 2 ≤ p) (hx : p*z < x) :
    Q p z < Q p y ∧ Q p y*a z < a x ∧ p*y < n := by
  have hz := h.after_two
  have hy := h.right
  have hh := (Nat.mul_le_mul_right y (show p*z+1 ≤ x by omega)).trans_lt h.fit
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm,Nat.add_mul,Nat.one_mul] at hh
  have hn : p*y < n := Nat.lt_of_mul_lt_mul_right (by omega : p*y*z < n*z)
  have ht := (Nat.mul_lt_mul_of_pos_right (PowerLoss.strict_index hn)
    (positive (by omega : 0 < z))).trans_le h.contact
  rw [←quot p y,Nat.mul_right_comm (Q p y)] at ht
  exact ⟨h.lower hp hz hy hn,Nat.lt_of_mul_lt_mul_right ht,hn⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.lower
#print axioms A211384Rounding.LastFall.FirstTie.lower_odd
#print axioms A211384Rounding.LastFall.FirstTie.remainder
