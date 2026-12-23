import A211384Track22RecoverTriShift

/-!
# An even intermediate index covers every base up to three quarters of the prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem tri_even_indices (hz : 8838 ≤ z) (hu : 4*z ≤ 3*q) :
    ∃ b d, 2 < b ∧ b < q ∧ 2*q-1 ≤ 3*b ∧
      3*1473 ≤ d ∧ 2*d ≤ z ∧ 2*d ≤ b ∧ b*(2*z) < (3*q+1)*d := by
  let b := 2*max 4419 ((q+2)/3)
  have hb : 2*q ≤ 3*b ∧ (3*b ≤ 2*q+4 ∨ b = 8838) := by unfold b;omega
  by_cases hl : b ≤ z
  · refine ⟨b,max 4419 ((q+2)/3),by omega,by omega,by omega,?_,?_,?_,?_⟩
    all_goals unfold b at *
    all_goals try omega
    rw [Nat.mul_right_comm,←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  refine ⟨b,z/2,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  have hh := Nat.mul_le_mul_right z (by omega : 3*b ≤ 2*q+4)
  have hs := Nat.mul_le_mul_left (3*q+1) (show z ≤ 2*(z/2)+1 by omega)
  have ht := Nat.mul_le_mul_left q (show 20 ≤ z by omega)
  have hv := Nat.mul_le_mul_right z (by omega : 50 ≤ q)
  nlinarith only [hh,hs,ht,hv,hz]

theorem FirstTie.tri_wide (h : FirstTie n z (2*z) (3*q))
    (hp : q.Prime) (hz : 8838 ≤ z) (hu : 4*z ≤ 3*q) :
    723*Q 2 q < Q 3 q := by
  obtain ⟨b,d,hb,hl,ht,hd,hm,hs,hf⟩ := tri_even_indices hz hu
  have hn := h.binary.1
  have hh := h.tri_shift hp hb hl ht (by omega) hm hs hf
  have hc := double_record
  have hg := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473) hd (by omega)
  have hw := (Nat.mul_le_mul_right ((Q 2 q-3)^2) (by omega : 724^2 ≤ Q 2 d)).trans_lt hh
  rw [←Nat.mul_pow] at hw
  have hj : 724*(Q 2 q-3) < Q 3 q := lt_of_not_ge (fun he => hw.not_ge (Nat.pow_le_pow_left he _))
  have := h.lower (by decide : 2 ≤ 2) (by decide : 2 < 1473) (by omega : 3*1473 ≤ q) (by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.tri_even_indices
#print axioms A211384Rounding.LastFall.FirstTie.tri_wide
