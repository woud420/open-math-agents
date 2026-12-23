import A211384Track22RecoverTriFloor

/-!
# Moving the upper comparison one step left permits smaller intermediate bases
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.tri_slide (h : FirstTie n z (2*z) (3*q))
    (hb : 2 < b) (hu : b < q) (hv : 2*q-1 ≤ 3*b)
    (hd : 2 < d) (hm : 2*d ≤ z) (hs : 2*d ≤ b) (hf : b*(2*z) < (3*q+1)*d) :
    a (2*q-1)*a (2*q-1) < a n*a b ∧ Q 2 d*Q 2 z*a b < a (3*q) := by
  have hn := h.binary.1
  have hz := h.after_two
  have hh := (h.previous (by omega : 1 < b) (by omega : 2*b ≤ 2*q-1)
    (le_rfl : 3*b ≤ 3*b) (by omega : 3*(2*q-1) < n) (by
      rw [Nat.mul_left_comm,←Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
      omega)).resolve_right (by omega)
  have ht := (h.previous (by omega : 1 < d) hs
    (by omega : 3*d ≤ 2*z) (by omega) hf).resolve_right (by omega)
  refine ⟨((Nat.mul_le_mul_left _ (term_mono hv)).trans_lt hh).trans_le
    (Nat.mul_le_mul_right _ (term_mono (by omega))),?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=a d)
  calc
    _ = a b*(Q 2 z*(Q 2 d*a d)) := by ac_rfl
    _ ≤ a b*a (2*z) := by rw [quot,←quot 2 z];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (term_mono hm))
    _ < _ := ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_slide
