import A211384Track22RecoverThirdScale

/-!
# Transferring a fractional jump to the tripled interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTie.large_binary (h : FirstTie n z (2*z) (3*z))
    (hz : 4419 ≤ z) : 524288 ≤ Q 2 z := by
  have hn := h.corner.1
  have hv := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473)
    (show 3*1473 ≤ z by omega) (by omega)
  have := double_record
  norm_num at this
  omega

theorem FirstTie.third_small (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) (hp : z.Prime) (hz : 4419 ≤ z)
    (hu : Q 2 z < Q 2 (3*z-1)) (hf : Q 3 (z-1)+3=Q 3 z)
    (ht : Q 3 (2*(z-1)) ≤ Q 3 (2*z-1)) :
    multiplier (2*z-1) ≤ 7 ∧ 8*a (n-6) < 7*a (n-3) := by
  have hn := h.corner.1
  have hh := (h.third_choice hd hp (by omega) hu hf ht).1
  have hl := h.large_binary hz
  have hv := third_fraction hh hp (by omega) (by omega)
  refine ⟨multiplier_less (by omega) (by rw [show 2*z-1-1=2*z-2 by omega];exact hv),?_⟩
  rw [show 2*z-2=2*(z-1) by omega] at hv
  have hh' := (Nat.mul_lt_mul_of_pos_left hv
    (q_pos (by decide : 0 < 3) (show 0 < 2*(z-1) by omega))).trans_le
    (Nat.mul_le_mul_right _ ht)
  rw [Nat.mul_left_comm _ 8,Nat.mul_left_comm _ 7,quot,quot,
    show 3*(2*(z-1))=n-6 by omega,show 3*(2*z-1)=n-3 by omega] at hh'
  exact hh'

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.large_binary
#print axioms A211384Rounding.LastFall.FirstTie.third_small
