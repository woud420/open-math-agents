import A211384Track22RecoverFirstDivisor

/-!
# An unbounded lower bound on the necessary rise at scale two
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.strict_six (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) : FirstTilt n z (2*z) (3*z) := by
  apply h.strict
  rw [h.corner.1,show 6*z=2*(3*z) by omega,←quot 2 (3*z),←quot 2 z,
    Nat.mul_right_comm (Q 2 (3*z))]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hd (positive (by have := h.base;omega)))
    (positive (by have := h.base;omega))

theorem FirstTie.square_rise (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) (hp : z.Prime) (hz : 150 ≤ z)
    (hu : Q 2 z < Q 2 (3*z-1)) (hf : Q 3 (z-1)+3=Q 3 z) :
    Q 2 z+3 ≤ 2*((Q 2 z - Q 2 (z-1))^2) := by
  have ht := h.strict_six hd
  have h₁ := (h.jump_forced hd hp hz hu hf).1
  have h₂ := (h.before_six (by omega : 2 < z-1) (by omega)).1
  obtain ⟨_,ha,hb⟩ := ht.six_pre_chain hp hz hu hf
  have hv := (ht.six_extra hp hz hu).2.1
  exact near_square h₁ h₂ (ha.trans hb) (hf.trans hv)
    (ratio_swap (by omega : 0 < z-1))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.strict_six
#print axioms A211384Rounding.LastFall.FirstTie.square_rise
