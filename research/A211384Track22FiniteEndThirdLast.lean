import A211384Track22FiniteEndThirdCommon

/-!
# A transfer at the last index below any even base
-/
namespace A211384Rounding

variable {q w t b c : Nat}

theorem end_last_fit (hq : 3≤q) (ho : ¬2∣q) (hw : 3≤w) :
    ∃ m, 0<m ∧ q*w≤m*(2*w-1) ∧ 3*(m*(2*w-1))<2*q*(2*w) := by
  by_cases hh : q=3 ∨ q=5
  · rcases hh with rfl|rfl
    · exact ⟨2,by omega,by omega,by omega⟩
    exact ⟨3,by omega,by omega,by omega⟩
  obtain ⟨m,hm,ht,hl⟩ := ceil_mul (by omega : 0<2*w-1)
    (Nat.mul_pos (by omega : 0<q) (by omega : 0<w))
  have hu := Nat.mul_le_mul_right w (by omega : 7≤q)
  rw [Nat.mul_assoc,Nat.mul_left_comm q 2]
  exact ⟨m,hm,ht,by omega⟩

theorem Peak.end_last_price (h : Peak 2 q (2*w)) (hw : 3≤w)
    (ha : b*Q 2 (q*w)*a (2*w)≤c*a (3*(2*w-1))) :
    b*a (2*w)≤c*Q 2 (q*(2*w))*a (2*w-1) := by
  have hq := h.pair.right.large
  have ho := h.pair.odd
  obtain ⟨m,hm,hl,hu⟩ := end_last_fit (by omega) (odd_prime_not_even h.pair.right
    (by omega)) hw
  have ht := Nat.mul_le_mul ha (term_mono hl)
  rw [Nat.mul_assoc c] at ht
  have hd := Nat.le_trans ht (Nat.mul_le_mul_left c
    (h.before.product (by decide : 0<3) hm (by omega) (.inl (by decide)) hu))
  have he := Nat.le_trans hd (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (term_mono (Nat.le_of_lt hu))))
  rw [Nat.mul_right_comm (b*_),Nat.mul_assoc b,quot,←Nat.mul_left_comm q 2,
    Nat.mul_assoc 2 q,←quot 2 (q*(2*w))] at he
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q)
    (by omega : 0<2*w)))
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = b*a (q*(2*w))*a (2*w))) (Nat.le_trans he (Nat.le_of_eq (by ac_rfl)))

theorem Peak.end_last (h : Peak 2 q (2*w)) (hw : 3≤w) (ha : b*Q 2 (q*w)≤c*Q 2 (2*w)) :
    b*a (2*w)≤c*Q 2 (q*(2*w))*a (2*w-1) := by
  apply h.end_last_price hw
  have hd := Nat.mul_le_mul_right (a (2*w)) ha
  rw [Nat.mul_assoc c,quot] at hd
  exact Nat.le_trans hd (Nat.mul_le_mul_left _ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.end_last_fit
#print axioms A211384Rounding.Peak.end_last_price
#print axioms A211384Rounding.Peak.end_last
