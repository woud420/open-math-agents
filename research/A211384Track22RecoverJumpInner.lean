import A211384Track22RecoverJumpResult

/-!
# Quantifying the earlier rise at every prime divisor with a large term
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem jump_inner (hr : 1 < r) (hs : s.Prime) (ht : 3 ≤ s) (hi : i=r*s) :
    a i-a (i-1) ≤ (Q r s-Q r (s-1))*a s + Q r s := by
  subst i
  have hx := prime_step (prime_iff.mpr hs) ht
  have hm := term_mono (show r*(s-1) ≤ r*s-1 by rw [Nat.mul_sub,Nat.mul_one];omega)
  rw [←quot r (s-1)] at hm
  have hv := quot r s
  rw [hx,Nat.mul_add,Nat.mul_one] at hv
  have hh := Nat.mul_le_mul_left (Q r s-Q r (s-1)) (term_mono (Nat.sub_le s 1))
  rw [Nat.sub_mul] at hh
  omega

theorem RestJump.factor (h : RestJump z t i)
    (hr : 1 < r) (hs : s.Prime) (ht : 3 ≤ s) (hi : i=r*s)
    (hl : 36*(t-z) ≤ a s) :
    Q r s < 36*(t-z)*(Q r s-Q r (s-1)) := by
  have hx := (term_mono h.right).trans_lt h.jump
  have hg := hx.trans_le (Nat.mul_le_mul_left _ (jump_inner hr hs ht hi))
  rw [hi,←quot r s,Nat.mul_add,←Nat.mul_assoc] at hg
  have hh := Nat.mul_le_mul_right (Q r s) hl
  rw [Nat.mul_comm (a s) (Q r s)] at hh
  have hw : Q r s*a s < 36*(t-z)*(Q r s-Q r (s-1))*a s := by
    rw [show 36*(t-z)=2*(18*(t-z)) by omega] at hh ⊢
    rw [Nat.mul_assoc 2] at hh
    rw [Nat.mul_assoc 2,Nat.mul_assoc 2]
    omega
  exact Nat.lt_of_mul_lt_mul_right hw

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.jump_inner
#print axioms A211384Rounding.LastFall.RestJump.factor
