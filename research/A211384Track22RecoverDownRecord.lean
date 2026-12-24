import A211384Track22RecoverDownMany

/-!
# Uniform earlier doubling records and stronger growth at shifted endpoints
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem record_before (b : ℕ) : ∃ w, ∀ n z x y i, FirstTie n z x y →
    w ≤ i → 2*i < n → b < Q 2 i := by
  obtain ⟨j,hj,hv⟩ := late_double b 2
  refine ⟨3*j,?_⟩
  intro n z x y i h hi hn
  have := h.lower (by decide : 2 ≤ 2) hj hi hn
  omega

theorem tri_deep_indices (hz : 20 ≤ z) (hu : 4*z ≤ 3*q) :
    ∃ b d, 2 < b ∧ b < q ∧ 2*q-1 ≤ 3*b ∧
      z ≤ 3*d ∧ 2*d ≤ z ∧ 2*d ≤ b ∧ b*(2*z) < (3*q+1)*d := by
  let b := 2*((q+2)/3)
  have hb : 2*q ≤ 3*b ∧ 3*b ≤ 2*q+4 := by unfold b;omega
  by_cases hl : b ≤ z
  · refine ⟨b,(q+2)/3,by omega,by omega,by omega,?_,?_,?_,?_⟩
    all_goals unfold b at *
    all_goals try omega
    rw [Nat.mul_right_comm,←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  refine ⟨b,z/2,by omega,by omega,by omega,by omega,by omega,by omega,?_⟩
  have hh := Nat.mul_le_mul_right z hb.2
  have hs := Nat.mul_le_mul_left (3*q+1) (show z ≤ 2*(z/2)+1 by omega)
  have ht := Nat.mul_le_mul_left q (show 20 ≤ z by omega)
  have hv := Nat.mul_le_mul_right z (by omega : 26 ≤ q)
  nlinarith only [hh,hs,ht,hv,hz]

theorem tri_high (c : ℕ) : ∃ w, ∀ n z q, FirstTie n z (2*z) (3*q) →
    q.Prime → w ≤ z → 4*z ≤ 3*q → c * Q 2 q < Q 3 q := by
  obtain ⟨u,hu⟩ := record_before ((2*c)^2+6)
  refine ⟨3*u+20,?_⟩
  intro n z q h hp hz hq
  obtain ⟨b,d,hb,hl,ht,hd,hm,hs,hf⟩ := tri_deep_indices (by omega : 20 ≤ z) hq
  have hn := h.binary.1
  have hh := h.tri_shift hp hb hl ht (by omega) hm hs hf
  have hg := hu _ _ _ _ d h (by omega) (by omega)
  have hc := hu _ _ _ _ q h (by omega) (by omega)
  have hw := (Nat.mul_le_mul_right ((Q 2 q-3)^2) (by omega : (2*c)^2 ≤ Q 2 d)).trans_lt hh
  rw [←Nat.mul_pow] at hw
  have hj : 2*c*(Q 2 q-3) < Q 3 q := lt_of_not_ge (fun he => hw.not_ge (Nat.pow_le_pow_left he _))
  rw [Nat.mul_comm 2 c,Nat.mul_assoc] at hj
  exact (Nat.mul_le_mul_left c (by omega : Q 2 q ≤ 2*(Q 2 q-3))).trans_lt hj

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.record_before
#print axioms A211384Rounding.LastFall.tri_deep_indices
#print axioms A211384Rounding.LastFall.tri_high
