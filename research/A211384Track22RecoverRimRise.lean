import A211384Track22RecoverRimBefore

/-!
# Both quotients must rise into the first comparison
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.close_third (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) (hz : 5 ≤ z) :
    a (3*z-2) ≤ Q 3 z*a (z-1) := by
  have hn := h.plus_five
  have hh := h.previous (by omega : 1 < z-1) (by omega : 2*(z-1) ≤ 2*z)
    (by omega : 3*(z-1) ≤ 3*z-2) (by omega : 6*z+2 < n) (by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,show 2*z*(3*z)=6*z*z by ring,
        Nat.add_mul,Nat.add_mul]
      have : 4*z ≤ 6*z*z := by nlinarith
      omega)
  have ht : a (6*z+2) = Q 2 z*(Q 3 z*a z+1) := by
    obtain ⟨h₀,h₂,_⟩ := h.close_edges hc
    rw [h₂,h₀]
    ring
  rw [ht,←quot 2 z,Nat.mul_assoc (Q 2 z),Nat.mul_assoc (Q 2 z) _ (a (z-1))] at hh
  have hv := Nat.le_of_mul_le_mul_left hh (q_pos (by decide) (by omega))
  have hg := PowerLoss.strict_index (by omega : z-1 < z)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm (Q 3 z),Nat.mul_comm (a z)] at hv
  by_contra! he
  have hl := Nat.mul_le_mul_right (a z) (show Q 3 z*a (z-1)+1 ≤ a (3*z-2) by omega)
  rw [Nat.add_mul,Nat.one_mul] at hl
  omega

theorem FirstTilt.close_rises (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) (hz : 5 ≤ z) :
    Q 2 (z-1) < Q 2 z ∧ Q 3 (z-1) < Q 3 z := by
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
    rw [quot]
    exact (PowerLoss.strict_index (by omega)).trans_le (h.close_before hc hz)
  apply Nat.lt_of_mul_lt_mul_right (a:=a (z-1))
  rw [quot]
  exact (PowerLoss.strict_index (by omega)).trans_le (h.close_third hc hz)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.close_third
#print axioms A211384Rounding.LastFall.FirstTilt.close_rises
