import A211384Track22RecoverJumpSelect

/-!
# The selected quotient drop excludes both prime powers and products without a rise
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTie.rest_low (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 6630 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z)
    (ht : 262144*a z < a t) (hl : 2*t ≤ 3*z)
    (hi : i ≤ t) (hx : a t ≤ 18*a i) :
    7281*Q 2 i < Q 2 z := by
  have hh := Nat.mul_le_mul_left (Q 2 i) (show 14562*a z < a i by omega).le
  rw [quot] at hh
  have hs := (term_mono (by omega : 2*i ≤ 3*z)).trans_lt
    (h.slow_middle hp (by omega) hu hd)
  rw [←quot 2 z,←Nat.mul_assoc] at hs
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hh
  have := Nat.lt_of_mul_lt_mul_right (hh.trans_lt hs)
  omega

structure RestJump (z t i : ℕ) : Prop where
  left : z < i
  right : i ≤ t
  composite : ¬ i.Prime
  fall : Q 2 i < Q 2 (i-1)
  term : a t ≤ 18*a i
  remains : Remains i
  shape : LiftProduct i ∨ ShiftTriple i
  jump : a t < 18*(t-z)*(a i-a (i-1))
  small : 7281*Q 2 i < Q 2 z
  count : multiplier i < 18*(t-z)
  limited : multiplier i ≤ Q 2 i

theorem FirstTie.rest_jump (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 8838*8838 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z)
    (ht : 2*((2*z+2)/3) ≤ t) (hl : 2*t ≤ 3*z) :
    ∃ i, RestJump z t i := by
  obtain ⟨hv,_⟩ := h.fast_core hp (by omega) hu hd rfl ht hl
  have hw := h.jump_rest hp hz hu hd ht hl
  obtain ⟨i,h₁,h₂,hr,h₃,h₄,h₅⟩ := rest_top hw
  have hs : LiftProduct i ∨ ShiftTriple i := by
    rcases pair_or_triple (by omega : 1 < i) hr.1 with ⟨r,s,hr',hs,hlt,he⟩|h'
    · left
      exact ⟨r,s,hr',hs,hlt,he,Nat.lt_of_not_ge (fun hh =>
        hr.2 ⟨s,hs,r,hr'.one_lt,hlt,he,hh⟩)⟩
    exact .inr h'
  have hh : ¬i.Prime := by
    intro he
    rw [prime_step (prime_iff.mpr he) (by omega),Nat.add_sub_cancel_left,Nat.mul_one] at h₅
    have := above (by omega : 1 < z)
    omega
  have hg := h.rest_low hp (by omega) hu hd hv hl h₂ h₄
  have ha := step_le (by omega : 3 ≤ i)
  have hx := ((term_mono h₂).trans_lt h₅).trans_le (Nat.mul_le_mul_left _
    (by omega : a i-a (i-1) ≤ modulus i))
  rw [←multiplier_eq (by omega : 0 < i)] at hx
  have hb := ratio_floor (by decide : 0 < 2) (by omega : 3 ≤ i)
  exact ⟨i,h₁,h₂,hh,h₃,h₄,hr,hs,h₅,hg,Nat.lt_of_mul_lt_mul_right hx,by unfold multiplier;omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.rest_low
#print axioms A211384Rounding.LastFall.FirstTie.rest_jump
