import A211384Track22RecoverStepGrowth

/-!
# Mandatory growth on all the recovery intervals and at the earlier prime factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {h L m : ℕ}

theorem FirstTie.smooth_gain (ht : FirstTie n z (2*z) (3*q)) (h₀ : StepWindow k L h)
    (hp : q.Prime) (hz : 8838*8838 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hb : 5*2^(stepCut k L h) ≤ z)
    (hv : 2*((2*z+2)/3) ≤ t) (hl : 2*t ≤ 3*z)
    (hi : RestJump z t i) :
    2^(stepGain k L) * Q 2 i^(13*h+1) < (72*Q 2 z)^(13*h+1) := by
  have hn := ht.binary.1
  have hm := ht.smooth_lower h₀ (b:=(2*z+2)/3) (by omega) (by omega)
  have he := Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos
    (q_pos (by decide : 0 < 2) (by have := hi.left;omega : 0 < i)) (n:=13*h+1))
  rw [←Nat.mul_pow] at he
  exact he.trans_le (Nat.pow_le_pow_left (ht.jump_record hp (by omega) hu hd hv hl hi).le _)

theorem FirstTie.smooth_factors (ht : FirstTie n z x y) (hi : RestJump z t i)
    (hl : 2*t ≤ 3*z) (hr : 1 < r) (hs : s.Prime) (he : i=r*s)
    (h₀ : StepWindow k L h) (hv : 2^(4*k) ≤ s)
    (hc : (18*z)^(13*h+1) ≤ 2^(k^2)) :
    Q r s < 36*(t-z)*(Q r s-Q r (s-1)) := by
  have hx := hi.right
  have hn := ht.floor
  have hm := lt_index hr hs.pos
  have hh := hc.trans (h₀.quadratic ht.prior (by omega : s < n) hv)
  have hh' : 18*z ≤ a s := le_of_not_gt fun ha =>
    (Nat.pow_lt_pow_left ha (by omega : 13*h+1 ≠ 0)).not_ge hh
  have hj := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ 4*k by have := h₀.room;have := h₀.low;omega)).trans hv
  have := hi.left
  exact hi.factor hr hs (by omega) he (by omega)

theorem FirstTie.smooth_return (ht : FirstTie n z (2*z) (3*q)) (h₀ : StepWindow k L h)
    (hp : q.Prime) (hz : 8838*8838 ≤ z) (hu : 2*z ≤ q)
    (hd : Q 2 (3*q) < Q 2 z) (hb : 5*2^(stepCut k L h) ≤ z)
    (hv : 2*((2*z+2)/3) ≤ t) (hl : 2*t ≤ 3*z) :
    ∃ i, RestJump z t i ∧
      2^(stepGain k L) * Q 2 i^(13*h+1) < (72*Q 2 z)^(13*h+1) ∧
      ∀ v, 3*z ≤ v → v < 3*q → Q 2 z < Q 2 v ∧
        (¬ Earlier n → 2^(stepGain k L)*Q 2 i^(13*h+1) <
          (72*bothBounds n 2 i (Q 2 i) (v-i))^(13*h+1)) := by
  obtain ⟨i,hi⟩ := ht.rest_jump hp hz hu hd hv hl
  have hh := ht.smooth_gain h₀ hp hz hu hd hb hv hl hi
  refine ⟨i,hi,hh,?_⟩
  intro v h₁ h₂
  have hi' := hi.right
  have hc : 3*i ≤ 3*q := by omega
  refine ⟨(ht.binary_band hi.left hc h₁ h₂).2.2,fun he => ?_⟩
  exact hh.trans_le (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (ht.all_returns hi.left hc h₁ h₂ he).2.1.le) _)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.smooth_gain
#print axioms A211384Rounding.LastFall.FirstTie.smooth_factors
#print axioms A211384Rounding.LastFall.FirstTie.smooth_return
