import A211384Track22FiniteSpanProjectWindow

/-!
# Counting large jumps inside a multiplicative interval
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i z b : Nat} {l : Finset Nat}

theorem SpanDrop.fan (h : SpanDrop q z b)
    (hl : ∀ j∈l, SpanPoint z j ∧ i<j ∧ j≤k) (hk : i≤k) :
    b^l.card*a (q*i)≤6^l.card*a (q*k) := by
  induction l using Finset.strongInductionOn generalizing k with
  | _ l ih =>
    by_cases hl' : l.Nonempty
    · let m := l.max' hl'
      have hm : m∈l := l.max'_mem _
      obtain ⟨hp,hh,hk'⟩ := hl m hm
      have h₀ := h.first hp
      have h₁ : ∀ j∈l.erase m, SpanPoint z j ∧ i<j ∧ j≤m-1 := by
        intro j hj
        obtain ⟨h₂,h₃⟩ := Finset.mem_erase.mp hj
        have h₄ : j≤m := Finset.le_max' l _ h₃
        exact ⟨(hl j h₃).1,(hl j h₃).2.1,by omega⟩
      have h₂ := ih (l.erase m) (Finset.erase_ssubset hm) h₁ (by omega)
      rw [← Finset.card_erase_add_one hm,Nat.pow_succ',@Nat.pow_succ' 6,Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
      have hs := Nat.le_trans h₀.le (Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul_left q hk')))
      rw [Nat.mul_left_comm b, Nat.mul_assoc 6, Nat.mul_left_comm 6]
      exact Nat.mul_le_mul_left _ hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hl',Finset.card_empty,Nat.pow_zero,Nat.pow_zero]
    exact Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul_left q hk))

theorem SpanDrop.fan_low (h : SpanDrop q z b) (hi : SpanPoint z i)
    (hl : ∀ j∈l, SpanPoint z j ∧ i<j ∧ j≤2*i) :
    b^l.card≤6^l.card*Q 2 z := by
  have h₀ := hi.1
  have hp := h.1.pair.right.large
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q) h₀))
  rw [Nat.mul_assoc]
  apply Nat.le_trans (h.fan hl (by omega))
  apply Nat.mul_le_mul_left
  rw [Nat.mul_left_comm q,←quot]
  exact Nat.mul_le_mul_right _ (h.low hi)

end A211384Rounding
#print axioms A211384Rounding.SpanDrop.fan
#print axioms A211384Rounding.SpanDrop.fan_low
