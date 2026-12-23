import A211384Track22RecoverThirdRemainder

/-!
# The jump multiplier is bounded by the size of the tripling decrease plus eleven
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTie.third_delta (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) (hp : z.Prime) (hz : 4419 ≤ z)
    (hu : Q 2 z < Q 2 (3*z-1)) (hf : Q 3 (z-1)+3=Q 3 z) :
    Q 2 z ≤ (Q 3 (2*(z-1))-Q 3 (2*z-1)+11)*(Q 2 z-Q 2 (z-1)-3) := by
  have hb := (h.jump_forced hd hp (by omega) hu hf).1
  obtain ⟨hc,hi,_⟩ := h.before_six (by omega : 2 < z-1) (by omega)
  have hv := hf.trans ((h.strict_six hd).six_extra hp (by omega) hu).2.1
  have hs := (h.third_band hd hp (by omega) hu hf).2
  have hh := (third_remainder hb hc hv hi (ratio_swap (by omega : 0 < z-1))).2.2
  have hr := h.square_rise hd hp (by omega) hu hf
  have hu' := h.large_binary hz
  have hl : 512 ≤ Q 2 z-Q 2 (z-1) := by
    by_contra! he
    have := Nat.pow_le_pow_left (show Q 2 z-Q 2 (z-1) ≤ 511 by omega) 2
    norm_num at this
    omega
  exact (third_threshold hh hl hr).trans (Nat.mul_le_mul_right _ (by omega))

theorem first_delta_bound (hp : z.Prime) (hz : 150 ≤ z)
    (hg : Q 2 z ≤ k*(Q 2 z-Q 2 (z-1)-3)) :
    multiplier (2*z-1) ≤ k := by
  have ha := Nat.mul_le_mul_right (a z) (six_price hp).2
  rw [pitch (by decide : 1 < 2) hp.pos] at ha
  have hg' := step_le (show 3 ≤ 2*z by omega)
  have hm := Nat.mul_lt_mul_of_pos_left (strict_index (by omega : z-1 < z))
    (q_pos (by decide : 0 < 2) (by omega : 0 < z-1))
  rw [quot,show 2*(z-1)=2*z-2 by omega] at hm
  have hd := Nat.mul_le_mul_right (a z) hg
  rw [quot,Nat.mul_assoc,Nat.sub_mul,Nat.sub_mul] at hd
  have hj : (Q 2 z*a z-Q 2 (z-1)*a z-3*a z) ≤ a (2*z-1)-a (2*z-2) := by
    rw [quot]
    omega
  have hh := hd.trans (Nat.mul_le_mul_left _ hj)
  have hi := strict_index (by omega : 2*z-2 < 2*z)
  apply multiplier_less (by omega)
  rw [show 2*z-1-1=2*z-2 by omega,Nat.add_mul,Nat.one_mul]
  rw [Nat.mul_sub] at hh
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.third_delta
#print axioms A211384Rounding.LastFall.first_delta_bound
