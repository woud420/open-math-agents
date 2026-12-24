import A211384Track22RecoverSlowLow
import A211384Track22RecoverSlowFour

/-!
# Two intervals with unbounded recovery requirements
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem slow_high_uniform (c : ℕ) : ∃ w, ∀ n z q, FirstTie n z (2*z) (3*q) →
    q.Prime → w ≤ z → 2*z ≤ q → Q 2 (3*q) < Q 2 z →
    ∀ i, 2*z ≤ i → i ≤ q → c*Q 2 i < Q 2 z := by
  obtain ⟨u,hu⟩ := tri_high (4*c)
  refine ⟨u+6,?_⟩
  intro n z q h hp hz hq hd i hi hl
  have hg := hu n z q h hp (by omega) (by omega)
  have ht := (h.slow_charge hp (by omega) (by omega) hd).2.2.2.2
  have hb := h.box.2
  have hs := h.slow_middle hp (by omega) hq hd
  have hh := term_mono (by omega : q ≤ 3*z)
  have hw := term_mono (Nat.mul_le_mul_left 2 hl)
  rw [←quot 2 i,←quot 2 q] at hw
  have hr := (Nat.mul_le_mul_left _ (term_mono hi)).trans (hw.trans
    (Nat.mul_le_mul_left _ (by omega : a q ≤ 2*a (2*z))))
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hr
  have he := Nat.mul_le_mul_left c (Nat.le_of_mul_le_mul_right hr (positive (by omega)))
  rw [Nat.mul_left_comm] at he
  rw [Nat.mul_assoc] at hg
  omega

theorem slow_both (c : ℕ) : ∃ w, ∀ n z q, FirstTie n z (2*z) (3*q) →
    q.Prime → w ≤ z → 2*z ≤ q → Q 2 (3*q) < Q 2 z →
    ∀ i, (2*((2*z+2)/3) ≤ i ∧ 4*i ≤ 3*q) ∨ (2*z ≤ i ∧ i ≤ q) →
    c*Q 2 i < Q 2 z ∧ ∀ t, 3*z ≤ t → t < 3*q → Q 2 z < Q 2 t ∧
    (¬Earlier n → c*Q 2 i < bothBounds n 2 i (Q 2 i) (t-i)) := by
  obtain ⟨u,hu⟩ := slow_high_uniform c
  obtain ⟨v,hv⟩ := record_before (8*c)
  refine ⟨u+2*v+6,?_⟩
  intro n z q h hp hz hq hd i hi
  have hn := h.binary.1
  have hh : c*Q 2 i < Q 2 z := by
    rcases hi with ⟨hl,hr⟩|⟨hl,hr⟩
    · have hg := h.slow_long hp (by omega) hq hd hl hr
      have ht := hv _ _ _ _ ((2*z+2)/3) h (by omega) (by omega)
      have hx := (Nat.mul_le_mul_right (Q 2 i) ht.le).trans_lt hg
      rw [Nat.mul_assoc] at hx
      omega
    exact hu n z q h hp (by omega) hq hd i hl hr
  refine ⟨hh,?_⟩
  intro t ht hl
  have hb : z < i := by omega
  have ha : 3*i ≤ 3*q := by omega
  exact ⟨(h.binary_band hb ha ht hl).2.2,
    fun he => hh.trans (h.all_returns hb ha ht hl he).2.1⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.slow_high_uniform
#print axioms A211384Rounding.LastFall.slow_both
