import A211384Track22RecoverFirstTiny

/-!
# The complete lcm gap at the preceding multiple of six
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.six (h : FirstTie n z x y) (hn : 6*z < n) :
    Q 2 z*Q 3 z*a z + L 2 3 z ≤ a (6*z) := by
  have hz := h.after_two
  have hp := (h.previous h.base le_rfl le_rfl hn (by
    rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc,show 2*3=6 by decide,Nat.add_mul,Nat.one_mul]
    omega)).resolve_right (by omega)
  rw [←quot 2 z,←quot 3 z,Nat.mul_mul_mul_comm,←Nat.mul_assoc] at hp
  have ht := Nat.lt_of_mul_lt_mul_right hp
  rw [←pair_eq,show 6*z=2*3*z by omega,
    ←top_value (by decide) (by decide) (by omega)] at ht
  have hh := Nat.mul_le_mul_right (L 2 3 z)
    (show G 2 3 z+1 ≤ H 2 3 z from Nat.lt_of_mul_lt_mul_right ht)
  rw [Nat.add_mul,Nat.one_mul,pair_eq,top_value (by decide) (by decide) (by omega)] at hh
  exact hh

theorem FirstTie.margin (h : FirstTie n z x y) (hn : 6*z < n) :
    (L 2 3 z+(a n-a (6*z)))*a z ≤ allowanceAt z x y := by
  have hm := h.six hn
  have he := h.contact
  rw [split_extra h.left,split_extra h.right] at he
  have ht : a n*a z ≤ (Q 2 z*Q 3 z*a z)*a z + allowanceAt z x y :=
    he.trans_eq (by unfold allowanceAt;ring)
  have hx := Nat.mul_le_mul_right (a z) hm
  have hv := Nat.mul_le_mul_right (a z) (term_mono hn.le)
  rw [Nat.add_mul] at hx
  rw [Nat.add_mul,Nat.sub_mul]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.six
#print axioms A211384Rounding.LastFall.FirstTie.margin
