import A211384Track22FourBoundMixedSix

/-!
# The three deletion inequality outside the small ratio rectangle
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fb_mixed_near (h : Prior n) (hx : 1000≤x) (hy : 26*x≤y)
    (hz : 2*y+10≤z) (hl : 2*z+10≤13*y) (ht : 26*z+100≤t) (hn : 26*t<n)
    (he : 6*y≤z ∨ 78*z≤t)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (13*y)≤b) (hi : Q 2 (13*z)≤b) (hj : Q 2 t≤b) (hk : Q 2 (13*t)≤b) :
    Q 13 x^2*Q 13 y*Q 13 z≤b^17*Q 13 t := by
  have h₁ := he.elim (fun hz' => h.fb_mixed_prefix_six hx hy hz' hl ht hn hc hf hg hh hi hj)
    (fun ht' => h.fb_mixed_prefix_far hx hy hz hl ht' hn hc hf hg hh hi hj)
  have h₂ := h.fb_mixed_middle_all (by omega : 1000≤y) (by omega) ht hn hf hi hj
  have h₃ := h.fb_mixed_nines (by omega : 10000≤z) ht hn hg hj
  have h₄ := h.fb_mixed_pack (by omega) hn hk
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₃) h₂
  rw [Nat.mul_mul_mul_comm (b^10),Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add] at h₅
  rw [Nat.pow_succ b 16,Nat.mul_assoc (b^16)]
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅ (Nat.mul_le_mul_left _ h₄))

end A211384Rounding
#print axioms A211384Rounding.Prior.fb_mixed_near
