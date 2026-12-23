import A211384Track22RecoverRimEdges

/-!
# The following increment is exactly the quotient of the two prime scales
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def nextJump (z : ℕ) := a (3*z+2)-a (3*z+1)

theorem FirstTilt.close_digit (h : FirstTilt n z (2*z+1) (3*z+1)) (hc : CloseSteps z) :
    Q 2 z*nextJump z < Q 3 z ∧ Q 3 z < Q 2 z*(nextJump z+1) ∧
    a (6*z+4) = a (6*z)+Q 2 z*(nextJump z+1) := by
  obtain ⟨h₀,_,h₃⟩ := h.close_edges hc
  have h₄ : a (6*z+4) = a (6*z)+Q 2 z*(nextJump z+1) := by
    have hj : a (3*z+2) = a (3*z)+(nextJump z+1) := by
      have := PowerLoss.strict_index (show 3*z+1 < 3*z+2 by omega)
      unfold nextJump
      have := hc.2
      omega
    rw [show 6*z+4=2*(3*z+2) by omega,←quot 2 (3*z+2),h.close_four hc,
      hj,Nat.mul_add,h₀,Nat.mul_assoc,quot]
  have ht := h.close_total hc
  rw [← h₀,h.plus_five] at ht
  have h₅ := PowerLoss.strict_index (show 6*z+4 < 6*z+5 by omega)
  have hv := PowerLoss.strict_index (show 6*z+3 < 6*z+4 by omega)
  refine ⟨?_,by omega,h₄⟩
  rw [Nat.mul_add,Nat.mul_one] at h₄
  omega

theorem FirstTilt.close_remainder (h : FirstTilt n z (2*z+1) (3*z+1)) (hc : CloseSteps z) :
    nextJump z = Q 3 z / Q 2 z ∧
    a n-a (n-1) ≤ Q 3 z % Q 2 z ∧ 0 < Q 3 z % Q 2 z := by
  have hp := q_pos (by decide : 0 < 2) (by have := h.base; omega : 0 < z)
  obtain ⟨hl,hu,h₄⟩ := h.close_digit hc
  have hq : nextJump z = Q 3 z / Q 2 z := by
    rw [Nat.mul_comm] at hl hu
    exact Nat.le_antisymm ((Nat.le_div_iff_mul_le hp).mpr hl.le)
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr hu))
  have ht := h.close_total hc
  rw [← (h.close_edges hc).1] at ht
  have he := Nat.mod_add_div (Q 3 z) (Q 2 z)
  rw [←hq] at he
  rw [Nat.mul_add,Nat.mul_one] at h₄
  rw [show n-1=6*z+4 by have := h.plus_five;omega]
  exact ⟨hq,by omega,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.close_digit
#print axioms A211384Rounding.LastFall.FirstTilt.close_remainder
