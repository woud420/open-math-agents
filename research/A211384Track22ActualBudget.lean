import A211384Track22ActualFloor

/-!
# An upper bound for products of individual divisor terms
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstSlow.pos (h : FirstSlow b c d i j) :
    0 < weight b c j :=
  Nat.mul_pos h.factor (positive (Nat.pow_pos (by have := h.base; omega : 0 < b)))

theorem FirstSlow.power (h : FirstSlow b c d i j) (hk : i ≤ k) (hl : k ≤ j)
    (hx : x ≤ b^k) : (c*a x)^(j-d) ≤ weight b c j ^ (k-d) := by
  have ht := h.rising.order h.start hk hl le_rfl
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (term_mono hx)) _).trans ht

theorem FirstSlow.single (h : FirstSlow b c d i j) (hk : i ≤ k) (hl : k ≤ j)
    (hx : x ≤ b^k) (hs : u^(j-d) ≤ weight b c j ^ (j-k-2)) (hr : k+2 ≤ j) :
    R b j^2*(c*(u*a x)) < weight b c j := by
  have hd := h.start
  have h₀ := h.late
  have h₁ := Nat.pow_lt_pow_left h.slow (by decide : 2 ≠ 0)
  rw [←Nat.pow_mul,Nat.mul_comm (j-d),Nat.pow_mul] at h₁
  have h₂ := Nat.mul_le_mul hs (h.power hk hl hx)
  rw [←Nat.mul_pow,←Nat.pow_add,show j-k-2+(k-d) = j-d-2 by omega,
    Nat.mul_left_comm u] at h₂
  have h₃ := (Nat.mul_lt_mul_of_pos_right h₁ (Nat.pow_pos (n:=j-d-2) h.pos))
  rw [←Nat.pow_add,show 2+(j-d-2)=j-d by omega] at h₃
  have h₄ := (Nat.mul_le_mul_left ((R b j ^ 2)^(j-d)) h₂).trans_lt h₃
  rw [←Nat.mul_pow] at h₄
  exact lt_of_not_ge fun he => h₄.not_ge (Nat.pow_le_pow_left he _)

theorem FirstSlow.pair (h : FirstSlow b c d i j) (hk : i ≤ k) (hl : i ≤ l)
    (he : k+l+2 ≤ j+d) (hx : x ≤ b^k) (hy : y ≤ b^l) :
    R b j^2*(c*(a y*a x)) < weight b c j := by
  have hs := h.start
  apply h.single hk (by omega) hx _ (by omega)
  have ha := Nat.le_mul_of_pos_left (a y) h.factor
  exact ((Nat.pow_le_pow_left ha _).trans (h.power hl (by omega) hy)).trans
    (Nat.pow_le_pow_right h.pos (by omega))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstSlow.pos
#print axioms A211384Rounding.LastFall.FirstSlow.power
#print axioms A211384Rounding.LastFall.FirstSlow.single
#print axioms A211384Rounding.LastFall.FirstSlow.pair
