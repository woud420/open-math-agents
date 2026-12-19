import A211384Track22FourBoundMixedFinish

/-!
# A three-deletion inequality with one close pair and a large last ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_mixed_transfer (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y)
    (hz : 2*y+10≤z) (hl : 2*z+10≤13*y) (ht : 200*z≤t) (hn : 26*t<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (13*y)≤b) (hi : Q 2 (13*z)≤b) (hj : Q 2 t≤b) (hk : Q 2 (13*t)≤b) :
    Q 13 x^2*(Q 13 y*Q 13 z)≤b^16*Q 13 t := by
  have h₁ := h.fb_mixed_prefix_large hx hy hz hl ht hn hc hf hg hh hi hj
  have h₂ := h.fb_mixed_middle (by omega : 1000≤y) (by omega) (by omega) hn hf hi hj
  have h₃ := h.fb_mixed_last (by omega : 1000≤z) ht hn hg hj
  have h₄ := h.fb_mixed_finish (by omega) hn hk
  have h₅ := Nat.mul_le_mul h₃ (Nat.mul_le_mul h₁ h₂)
  rw [Nat.mul_mul_mul_comm (b^10),Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add] at h₅
  rw [Nat.pow_succ b 15,Nat.mul_assoc (b^15)]
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₄))

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_mixed_transfer
