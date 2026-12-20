import A211384Track22FiniteReturnReserve
import A211384Track22FiniteSquareSlotHalf

/-!
# Strict drop and a sharp eightfold cutoff at bounded first multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_paid (hp : 1<p) (hq : 1<q) (hz : 1<z)
    (hv : a (p*q)≤Q q (z-1)) : RowPaid p q z := by
  have he : Q p (z-1)*a (z-1)+1≤a (p*z-1) := by
    rw [quot]
    have hi := gap (prev_index hp hz)
    rw [Nat.mul_sub,Nat.mul_one] at hi
    have := Nat.le_mul_of_pos_right p (by omega : 0<z)
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have hb : Q q (z-1)*a (z-1)≤a (q*z-1) := by
    rw [quot];exact term_mono (prev_index hq hz)
  unfold RowPaid previousRow
  rw [Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _)
    (Nat.le_trans (Nat.le_of_eq (by grind)) (Nat.mul_le_mul he hb))

theorem Peak.return_strict (h : Peak p q z) (hz : 27≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b)
    (hv : a (p*q)≤Q q z) :
    Q q z<Q q (z-1) ∧ 2*Q q (p*z)<Q q (z-1) ∧ RowPaid p q z := by
  obtain ⟨ha,hc⟩ := ((h.crossing (by omega)).ridge_iff hb hs).mp hf
  have hh := h.symm.crossing (by omega)
  obtain ⟨h₁,h₂⟩ := hh.strict_previous hb (oneSided_swap hs) (hh.reset hc ha hb) (by
    rw [Nat.mul_comm q p]
    exact Nat.le_trans hv (Nat.le_mul_of_pos_right _ (by have := h.pair.left.large;omega)))
  exact ⟨h₁,h₂,return_paid h.pair.left.large h.pair.right.large h.base
    (Nat.le_trans hv h₁.le)⟩

theorem return_strict_uniform (b : Nat) :
    ∃ w, ∀ p q z, Peak p q z → p≤b → w≤z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      Q q z<Q q (z-1) ∧ 2*Q q (p*z)<Q q (z-1) ∧ RowPaid p q z ∧
      (NearHalf p q z (a (z-1)) ∨ 8*a (z-1)<a z) := by
  obtain ⟨u,hu⟩ := return_reserve_uniform b 1
  refine ⟨u+27,?_⟩
  intro p q z h hp hz hs hf
  have hq := h.pair.right.large
  have ht := lt_index h.pair.left.large (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at ht
  have hv := hu _ _ _ _ h.before h.pair.left.large hp hq (by omega) ht
  rw [Nat.one_mul] at hv
  obtain ⟨h₁,h₂,h₃⟩ := h.return_strict (by omega) (by omega) hs hf hv
  exact ⟨h₁,h₂,h₃,(h.crossing (by omega)).slot_risk_half
    (h.risk (by omega) hs hf (positive (by omega)) h₃)⟩

end A211384Rounding
#print axioms A211384Rounding.return_paid
#print axioms A211384Rounding.Peak.return_strict
#print axioms A211384Rounding.return_strict_uniform
