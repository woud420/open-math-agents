import A211384Track22RecoverTriFull

/-!
# Two earlier comparisons enclosing the same middle term
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.tri_frame (h : FirstTie n z (2*z) (3*q))
    (hz : z < b) (hu : b ≤ q) (hv : 2*q ≤ 3*b)
    (hd : 2 < d) (hm : 2*d ≤ z) (hf : b*(2*z) < (3*q+1)*d) :
    a (2*q)*a (2*q) < a n*a b ∧ Q 2 d*Q 2 z*a b < a (3*q) := by
  have hn := h.binary.1
  have hb := h.after_two
  have hh := h.larger hz (by omega : 2*b ≤ 2*q) le_rfl (by
    rw [hn,Nat.add_mul,Nat.one_mul,show 2*q*(3*b)=2*(3*q)*b by ac_rfl]
    omega)
  have ht := (h.previous (by omega : 1 < d) (by omega : 2*d ≤ b)
    (by omega : 3*d ≤ 2*z) (by omega) hf).resolve_right (by omega)
  refine ⟨(Nat.mul_le_mul_left _ (term_mono hv)).trans_lt hh,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=a d)
  calc
    _ = a b*(Q 2 z*(Q 2 d*a d)) := by ac_rfl
    _ ≤ a b*a (2*z) := by rw [quot,←quot 2 z];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (term_mono hm))
    _ < _ := ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.tri_frame
