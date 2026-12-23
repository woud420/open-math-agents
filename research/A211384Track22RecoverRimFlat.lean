import A211384Track22RecoverGridSeven

/-!
# A small excess above an integral scale forces an exact quotient equality
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem flat_transfer (hh : Q p z ≤ Q p y)
    (hn : p*y ≤ n) (hd : a n*a z < a x*a y)
    (ht : a x-a (p*z) ≤ a z) : Q p y = Q p z := by
  apply le_antisymm _ hh
  by_contra! he
  have hv := Nat.mul_le_mul_right (a y) (show Q p z+1 ≤ Q p y by omega)
  rw [quot p y] at hv
  have hl := (Nat.mul_le_mul_right (a z) (hv.trans (term_mono hn))).trans_lt hd
  rw [Nat.mul_right_comm, Nat.add_mul,Nat.one_mul,quot] at hl
  have := Nat.lt_of_mul_lt_mul_right hl
  omega

theorem FirstTilt.flat_two (h : FirstTilt n z x y) (hx : 2*z < x)
    (ht : a x-a (2*z) ≤ a z) :
    Q 2 y = Q 2 z := by
  have hy := h.right
  have hz := h.base
  have hn : 2*y < n := by
    apply Nat.lt_of_mul_lt_mul_right (a:=z)
    have hh := (Nat.mul_le_mul_right y (show 2*z+1 ≤ x by omega)).trans_lt h.fit
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm,Nat.add_mul,Nat.one_mul] at hh
    omega
  exact flat_transfer (h.binary_pre hz hy hn) hn.le h.loss ht

theorem FirstTilt.flat_three (h : FirstTilt n z x y) (hy : 3*z < y)
    (ht : a y-a (3*z) ≤ a z) :
    Q 3 x = Q 3 z := by
  have hx := h.left
  have hz := h.base
  have hn : 3*x < n := by
    apply Nat.lt_of_mul_lt_mul_right (a:=z)
    have hh := (Nat.mul_le_mul_left x (show 3*z+1 ≤ y by omega)).trans_lt h.fit
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm x 3,
      Nat.add_mul,Nat.one_mul] at hh
    omega
  exact flat_transfer (h.ternary_pre hz hx hn) hn.le
    (by rw [Nat.mul_comm (a y)];exact h.loss) ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.flat_transfer
#print axioms A211384Rounding.LastFall.FirstTilt.flat_two
#print axioms A211384Rounding.LastFall.FirstTilt.flat_three
