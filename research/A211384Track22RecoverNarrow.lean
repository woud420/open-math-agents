import A211384Track22RecoverPulseTest

/-!
# Two simultaneous limits on the slow intervals at a binary loss
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.dual_low (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hq : q ≤ z) (hm : modulus y ≤ b*a q) :
    dropAt z y*a z < b*a q ∧ dropAt z y*a y < b*a (2*z) ∧
    dropAt z y * a z * a y < b * a q * a (2*z) := by
  have hv := (h.debit hy).2.trans_le (Nat.mul_le_mul_right _ hm)
  rw [Nat.mul_right_comm (dropAt z y)] at hv
  refine ⟨(h.less_jump hy).2.trans_le hm,?_,hv⟩
  have hi := hv.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b (term_mono hq)))
  rw [Nat.mul_right_comm (dropAt z y),Nat.mul_right_comm b] at hi
  exact Nat.lt_of_mul_lt_mul_right hi

theorem FirstTilt.low_box (h : FirstTilt n z (2*z) y) (hy : 3*z < y)
    (hq : 150 ≤ q) (hl : q ≤ z) (hm : modulus y ≤ b*a q) (hb : b ≤ 24) :
    z < 2*q ∧ y < 4*z := by
  have hn := h.floor
  have hd := (h.loss_cost hy).1
  obtain ⟨h₁,h₂,_⟩ := h.dual_low hy hl hm
  constructor
  · by_contra! he
    have hv := (Nat.le_mul_of_pos_left _ hd).trans_lt h₁
    exact hv.not_ge ((Nat.mul_le_mul_right _ hb).trans
      ((h.by_two hq (by omega)).trans (term_mono he)))
  by_contra! he
  have hv := (Nat.le_mul_of_pos_left _ hd).trans_lt h₂
  exact hv.not_ge ((Nat.mul_le_mul_right _ hb).trans
    ((h.by_two (by omega : 150 ≤ 2*z) (by omega)).trans (term_mono (by omega))))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.dual_low
#print axioms A211384Rounding.LastFall.FirstTilt.low_box
