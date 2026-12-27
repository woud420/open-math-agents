import A211384Track22RecoverScaleSlow

/-!
# A forced large recovery from a third factor without a linear cap
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem FirstTie.surge (h : FirstTie n z x y) (hc : 4 ≤ c)
    (hu : c*z+1 < Q 2 z) :
    ∃ i, z < i ∧ i ≤ 2*z ∧ ShiftTriple i ∧ c*a z < a i-a (i-1) := by
  by_contra! he
  have hz := h.after_two
  have hn := h.floor
  have hx (i) (hi : z < i) (hv : i ≤ 2*z) : a i ≤ a (i-1)+c*a z := by
    by_cases ht : ShiftTriple i
    · have := he i hi hv ht
      omega
    have hh := (h.simple_modulus (by omega) (by omega) hv ht).trans
      (Nat.mul_le_mul_right _ hc)
    exact (step_le (by omega)).trans (Nat.add_le_add_left hh _)
  have hv := span_upper (by omega : z ≤ 2*z) hx
  apply hu.not_ge
  apply Nat.le_of_mul_le_mul_right _ (positive (show 0 < z by omega))
  rw [quot]
  exact hv.trans_eq (by rw [show 2*z-z=z by omega];ring)

theorem scale_surge (c : ℕ) :
    ∀ᶠ z : ℕ in atTop, ∀ n q, SlowLoss n z q →
      ∃ i, z < i ∧ i ≤ 2*z ∧ ShiftTriple i ∧ c*a z < a i-a (i-1) ∧
        Q 2 i < Q 2 (3*q) ∧ ∀ v, 3*z ≤ v → v < 3*q →
          Q 2 z < Q 2 v ∧ (¬ Earlier n → Q 2 z < bothBounds n 2 i (Q 2 i) (v-i)) := by
  filter_upwards [scale_superlinear (c+5)] with z hz
  intro n q h
  have hh := h.high
  have hq := h.wide
  have hu := hz _ _ h
  rw [Nat.add_mul] at hu
  obtain ⟨i,hl,ht,hs,hg⟩ := h.first.surge (by omega : 4 ≤ c+4)
    (by rw [Nat.add_mul];omega)
  refine ⟨i,hl,ht,hs,(Nat.mul_le_mul_right _ (Nat.le_add_right c 4)).trans_lt hg,
    (h.first.binary_band hl (by omega) (le_refl _) (by omega)).1,fun v hv hw => ?_⟩
  exact ⟨(h.first.binary_band hl (by omega) hv hw).2.2,fun h' =>
    (h.first.all_returns hl (by omega) hv hw h').2.1⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.surge
#print axioms A211384Rounding.LastFall.scale_surge
