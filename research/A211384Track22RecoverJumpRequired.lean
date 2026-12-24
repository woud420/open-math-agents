import A211384Track22RecoverJumpRecord

/-!
# A large jump with many simultaneous rises and a necessary return
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem jump_required (c k : ℕ) : ∃ w, ∀ n z q t, FirstTie n z (2*z) (3*q) →
    q.Prime → w ≤ z → 2*z ≤ q → Q 2 (3*q) < Q 2 z →
    2*((2*z+2)/3) ≤ t → 2*t ≤ 3*z →
    ∃ i, RestJump z t i ∧
      (∀ r s, 1 < r → s.Prime → i=r*s → i ≤ s^k →
        Q r s < 36*(t-z)*(Q r s-Q r (s-1))) ∧
      c*Q 2 i < Q 2 z ∧ ∀ v, 3*z ≤ v → v < 3*q → Q 2 z < Q 2 v ∧
        (¬ Earlier n → Q 2 z < bothBounds n 2 i (Q 2 i) (v-i)) := by
  obtain ⟨w,hw⟩ := jump_degree k
  obtain ⟨u,hu⟩ := record_before (72*c)
  refine ⟨w+2*u+8838*8838,?_⟩
  intro n z q t h hp hz hq hd ht hl
  obtain ⟨i,hj⟩ := h.rest_jump hp (by omega) hq hd ht hl
  have hn := h.binary.1
  have hb := hu _ _ _ _ ((2*z+2)/3) h (by omega) (by omega)
  have hf := (Nat.mul_le_mul_right (Q 2 i) hb.le).trans_lt
    (h.jump_record hp (by omega) hq hd ht hl hj)
  rw [Nat.mul_assoc] at hf
  refine ⟨i,hj,hw n z _ _ t i h (by omega) hl hj,by omega,?_⟩
  intro v hv hv'
  have hh := hj.right
  have ha : 3*i ≤ 3*q := by omega
  exact ⟨(h.binary_band hj.left ha hv hv').2.2,
    fun he => (h.all_returns hj.left ha hv hv' he).2.1⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.jump_required
