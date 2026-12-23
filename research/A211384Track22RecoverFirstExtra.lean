import A211384Track22RecoverFirstBox

/-!
# A full copy of the base term is necessary on each free side
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem strict_copy (hl : p*y < n) (hg : Q p z < Q p y)
    (hz : 0 < z) (hc : a n*a z ≤ a x*a y) :
    a (p*z) + a z < a x := by
  have hv := Nat.mul_le_mul_right (a y) (show Q p z+1 ≤ Q p y by omega)
  rw [quot] at hv
  have hh := (Nat.mul_lt_mul_of_pos_right
    (hv.trans_lt (PowerLoss.strict_index hl)) (positive hz)).trans_le hc
  rw [Nat.mul_right_comm,Nat.add_mul,Nat.one_mul,quot] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem FirstTie.free_two (h : FirstTie n z x y) (hx : 2*z < x) (hz : 2 < z) :
    2*y < n ∧ Q 2 z < Q 2 y ∧ a (2*z)+a z < a x := by
  have hy := h.right
  have hh := (Nat.mul_le_mul_right y (show 2*z+1 ≤ x by omega)).trans_lt h.fit
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm,Nat.add_mul,Nat.one_mul] at hh
  have hn : 2*y < n := by
    apply Nat.lt_of_mul_lt_mul_right (a:=z);omega
  have ht := (h.previous h.base le_rfl hy hn (by
    rw [Nat.mul_right_comm,Nat.add_mul,Nat.one_mul];omega)).resolve_right (by omega)
  rw [←quot 2 z,←quot 2 y,Nat.mul_right_comm (Q 2 z)] at ht
  have hg := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right ht)
  exact ⟨hn,hg,strict_copy hn hg (by omega) h.contact⟩

theorem FirstTie.free_three (h : FirstTie n z x y) (hy : 3*z < y) (hz : 2 < z) :
    3*x < n ∧ Q 3 z < Q 3 x ∧ a (3*z)+a z < a y := by
  have hx := h.left
  have hh := (Nat.mul_le_mul_left x (show 3*z+1 ≤ y by omega)).trans_lt h.fit
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm x 3,Nat.add_mul,Nat.one_mul] at hh
  have hn : 3*x < n := by
    apply Nat.lt_of_mul_lt_mul_right (a:=z);omega
  have ht := (h.previous h.base hx le_rfl hn (by
    rw [Nat.mul_left_comm,←Nat.mul_assoc,Nat.add_mul,Nat.one_mul];omega)).resolve_right (by omega)
  rw [←quot 3 z,←quot 3 x,Nat.mul_left_comm,Nat.mul_assoc] at ht
  have hg := Nat.lt_of_mul_lt_mul_right ht
  exact ⟨hn,hg,strict_copy hn hg (by omega) (by rw [Nat.mul_comm (a y)]; exact h.contact)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.strict_copy
#print axioms A211384Rounding.LastFall.FirstTie.free_two
#print axioms A211384Rounding.LastFall.FirstTie.free_three
