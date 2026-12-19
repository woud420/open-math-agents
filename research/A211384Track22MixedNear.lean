import A211384Track22MixedEleven
import A211384Track22FourBoundFirst

/-!
# Paying for an earlier deletion from the growth across a close pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.mixed_close_growth (h : Prior n) (hy : 100≤y) (hz : 2*y+3≤z)
    (hl : 2*z≤7*y) (hn : 14*z<n) (hf : Q 2 y≤b) (hh : Q 2 (7*z)≤b) :
    a z*Q 7 y≤b^3*(a y*Q 7 z) := by
  obtain ⟨u,v,hu,hv,hi,hj,hr,hs,ht,hk,hm⟩ := close_placement hy hz hl
  have h₁ := h.close_one hu hi hr (by decide : 0<5) (by decide) (by omega) hf
  have h₂ := h.close_one hv hj hs (by decide : 0<9) (by decide) (by omega) hf
  have h₃ := close_pair ht hk hm hh
  rw [← quot 7 y,← quot 7 z] at h₃
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (positive (by omega : 0<z))
    (positive (by omega : 0<y)))
  apply Nat.le_trans _ (Nat.le_trans
    (Nat.mul_le_mul_right (Q 7 y*a y) (Nat.mul_le_mul h₁ h₂)) _)
  · exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_trans _ (Nat.le_trans (Nat.mul_le_mul_right ((b*a y)*(b*a y)) h₃) _)
  · exact Nat.le_of_eq (by ac_rfl)
  rw [Nat.pow_succ b 2,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.mixed_near (h : Prior n) (hy : 100≤y) (hz : 2*y+3≤z)
    (hl : 2*z≤7*y) (hn : 14*z<n) (hf : Q 2 y≤b) (hg : Q 2 z≤b)
    (hh : Q 2 (7*z)≤b) :
    Q 2 ((z+1)/2)*Q 7 y≤b^4*Q 7 z := by
  have h₁ := h.mixed_close_growth hy hz hl hn hf hh
  have h₂ := Nat.mul_le_mul_left (Q 2 ((z+1)/2)) (term_mono (by omega : y≤(z+1)/2))
  rw [quot] at h₂
  have h₃ := Nat.mul_le_mul_right (a z) hg
  rw [quot] at h₃
  have h₄ := Nat.le_trans h₂ (Nat.le_trans (term_mono (by omega)) h₃)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<y))
  rw [Nat.mul_right_comm]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₄)
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₁)
  rw [Nat.pow_succ b 3]
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.mixed_three (h : Prior n) (hx : 1000≤x) (hy : 14*x≤y)
    (hz : 2*y+3≤z) (hl : 2*z≤7*y) (hn : 14*z<n) (hc : Q 2 x≤b)
    (hf : Q 2 y≤b) (hg : Q 2 z≤b) (hh : Q 2 (7*z)≤b) :
    Q 7 x*Q 7 y≤b^7*Q 7 z := by
  have ha := h.fb_first hx hy (by omega : 2*y≤z) hn hc hf hg
  have hb := h.mixed_near (by omega) hz hl hn hf hg hh
  have ht := Nat.mul_le_mul_right (Q 7 y) ha
  rw [Nat.mul_assoc] at ht
  rw [show 7=3+4 from rfl,Nat.pow_add,Nat.mul_assoc]
  exact Nat.le_trans ht (Nat.mul_le_mul_left _ hb)

end A211384Rounding
#print axioms A211384Rounding.Prior.mixed_close_growth
#print axioms A211384Rounding.Prior.mixed_near
#print axioms A211384Rounding.Prior.mixed_three
