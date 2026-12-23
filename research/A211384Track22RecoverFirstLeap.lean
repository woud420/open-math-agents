import A211384Track22RecoverFirstRoot
import A211384Track22RecoverOddGrowth

/-!
# The term preceding twice a prime must jump by many base values
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem FirstTie.jump_scale (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) (hp : z.Prime) (hz : 150 ≤ z)
    (hu : Q 2 z < Q 2 (3*z-1)) (hf : Q 3 (z-1)+3=Q 3 z)
    (hk : 2*((k+3)^2) < Q 2 z+3) :
    k*a z < a (2*z-1)-a (2*z-2) ∧ k*a z < modulus (2*z-1) := by
  have hs := h.square_rise hd hp hz hu hf
  have hb : Q 2 (z-1)+(k+4) ≤ Q 2 z := by
    by_contra! h'
    exact hk.not_ge (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
  have ha := Nat.mul_le_mul_right (a z) (six_price hp).2
  rw [pitch (by decide : 1 < 2) hp.pos] at ha
  have hg := step_le (show 3 ≤ 2*z by omega)
  have hi := step_le (show 3 ≤ 2*z-1 by omega)
  have hx := term_mono (show z-1 ≤ z by omega)
  have h₀ := Nat.mul_le_mul_left (Q 2 (z-1)) hx
  rw [quot,show 2*(z-1)=2*z-2 by omega] at h₀
  have h₁ := Nat.mul_le_mul_right (a z) hb
  rw [Nat.add_mul,Nat.add_mul,quot] at h₁
  rw [show 2*z-1-1=2*z-2 by omega] at hi
  have := positive hp.pos
  constructor <;> omega

theorem FirstTie.jump_large (h : FirstTie n z (2*z) (3*z))
    (hd : Q 2 (3*z) < Q 2 z) (hp : z.Prime) (hz : 4419 ≤ z)
    (hu : Q 2 z < Q 2 (3*z-1)) (hf : Q 3 (z-1)+3=Q 3 z) :
    509*a z < modulus (2*z-1) := by
  have hn := h.corner.1
  have hr := double_record.trans ((h.strict_six hd).binary_pre (by decide : 1 < 1473)
    (by omega : 3*1473 ≤ z) (by omega))
  exact (h.jump_scale hd hp (by omega) hu hf (k:=509) (by norm_num at hr ⊢;omega)).2

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.jump_scale
#print axioms A211384Rounding.LastFall.FirstTie.jump_large
