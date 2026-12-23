import A211384Track22RecoverRimDigit

/-!
# A strict rise into the exact doubling quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.close_before (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) (hz : 5 ≤ z) :
    a (2*z-1) ≤ Q 2 z*a (z-1) := by
  have hn := h.plus_five
  have hh := h.previous (by omega : 1 < z-1) (by omega : 2*(z-1) ≤ 2*z-1)
    (by omega : 3*(z-1) ≤ 3*z) (by omega : 6*z+3 < n) (by
      rw [Nat.sub_mul,Nat.mul_sub,Nat.one_mul,Nat.mul_one,show 2*z*(3*z)=6*z*z by ring,
        Nat.add_mul,Nat.add_mul]
      have : 3*z ≤ 6*z*z := by nlinarith
      omega)
  have ht : a (6*z+3) = Q 3 z*(Q 2 z*a z+1) := by
    obtain ⟨h₀,_,h₃⟩ := h.close_edges hc
    rw [h₃,h₀]
    ring
  rw [ht,←quot 3 z,Nat.mul_left_comm,Nat.mul_assoc (Q 3 z)] at hh
  have hv := Nat.le_of_mul_le_mul_left hh (q_pos (by decide) (by omega))
  have hg := PowerLoss.strict_index (by omega : z-1 < z)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm (Q 2 z)] at hv
  by_contra! he
  have hl := Nat.mul_le_mul_right (a z) (show Q 2 z*a (z-1)+1 ≤ a (2*z-1) by omega)
  rw [Nat.add_mul,Nat.one_mul] at hl
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.close_before
