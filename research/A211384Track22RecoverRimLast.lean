import A211384Track22RecoverRimRise

/-!
# Reaching the immediate predecessor on the tripling side
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.close_last (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) (hz : 6 ≤ z) :
    a (3*z-1) ≤ Q 3 z*a (z-1)+nextJump z := by
  have hn := h.plus_five
  have hh := h.previous (by omega : 1 < z-1) (by omega : 2*(z-1) ≤ 2*z)
    (by omega : 3*(z-1) ≤ 3*z-1) (by omega : 6*z+4 < n) (by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,show 2*z*(3*z)=6*z*z by ring,
        Nat.add_mul,Nat.add_mul]
      have : 2*z ≤ 6*z*z := by nlinarith
      omega)
  have ht : a (6*z+4) = Q 2 z*(Q 3 z*a z+(nextJump z+1)) := by
    rw [(h.close_digit hc).2.2,(h.close_edges hc).1]
    ring
  rw [ht,←quot 2 z,Nat.mul_assoc (Q 2 z),Nat.mul_assoc (Q 2 z) _ (a (z-1))] at hh
  have hv := Nat.le_of_mul_le_mul_left hh (q_pos (by decide) (by omega))
  have hg := Nat.mul_lt_mul_of_pos_left (PowerLoss.strict_index (by omega : z-1 < z))
    (show 0 < nextJump z+1 by omega)
  rw [Nat.add_mul,Nat.mul_right_comm (Q 3 z),Nat.mul_comm (a z)] at hv
  by_contra! he
  have hl := Nat.mul_le_mul_right (a z) (show Q 3 z*a (z-1)+(nextJump z+1) ≤ a (3*z-1) by omega)
  rw [Nat.add_mul] at hl
  omega

theorem FirstTilt.close_costs (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) (hz : 6 ≤ z) :
    Q 2 z*(a z-a (z-1)) ≤ a (2*z)-a (2*z-1) ∧
    Q 3 z*(a z-a (z-1)) ≤ a (3*z)-a (3*z-1)+nextJump z := by
  have := h.close_before hc (by omega)
  have := h.close_last hc hz
  rw [Nat.mul_sub,Nat.mul_sub,quot,quot]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.close_last
#print axioms A211384Rounding.LastFall.FirstTilt.close_costs
