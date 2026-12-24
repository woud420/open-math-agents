import A211384Track22RecoverJumpMass

/-!
# A composite with a large jump and a subsequent recovery from a small quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

structure ShortJump (z t i : ℕ) : Prop where
  left : z < i
  right : i ≤ t
  composite : ¬ i.Prime
  fall : Q 2 i < Q 2 (i-1)
  term : a t ≤ 6*a i
  jump : a t < 6*(t-z)*(a i-a (i-1))
  small : 21845*Q 2 i < Q 2 z
  count : multiplier i < 6*(t-z)
  limited : multiplier i ≤ Q 2 i

theorem FirstTie.short_jump (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z)
    (ht : 2*((2*z+2)/3) ≤ t) (hl : 2*t ≤ 3*z) :
    ∃ i, ShortJump z t i := by
  obtain ⟨hv,hw⟩ := h.fast_core hp hz hu hd rfl ht hl
  obtain ⟨i,h₁,h₂,h₃,h₄,h₅⟩ := jump_top hw
  have hh : ¬i.Prime := by
    intro he
    rw [prime_step (prime_iff.mpr he) (by omega),Nat.add_sub_cancel_left,Nat.mul_one] at h₅
    have := above (by omega : 1 < z)
    omega
  have hg := h.jump_low hp hz hu hd hv hl h₂ h₄
  have ha := step_le (by omega : 3 ≤ i)
  have hx := ((term_mono h₂).trans_lt h₅).trans_le (Nat.mul_le_mul_left _
    (by omega : a i-a (i-1) ≤ modulus i))
  rw [←multiplier_eq (by omega : 0 < i)] at hx
  have hb := ratio_floor (by decide : 0 < 2) (by omega : 3 ≤ i)
  exact ⟨i,h₁,h₂,hh,h₃,h₄,h₅,hg,Nat.lt_of_mul_lt_mul_right hx,by unfold multiplier;omega⟩

theorem FirstTie.jump_recovery (h : FirstTie n z (2*z) (3*q))
    (hu : 2*z ≤ q) (hl : 2*t ≤ 3*z)
    (hi : ShortJump z t i) (hv : 3*z ≤ v) (hw : v < 3*q) (he : ¬ Earlier n) :
    21845*Q 2 i < Q 2 z ∧ Q 2 z < Q 2 v ∧
      Q 2 z < bothBounds n 2 i (Q 2 i) (v-i) := by
  have hh := hi.right
  have hb : 3*i ≤ 3*q := by omega
  exact ⟨hi.small,(h.binary_band hi.left hb hv hw).2.2,(h.all_returns hi.left hb hv hw he).2.1⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.short_jump
#print axioms A211384Rounding.LastFall.FirstTie.jump_recovery
