import A211384Track22FiniteSpanProjectPoints

/-!
# Disjoint jumps over closer odd divisors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i z b : Nat} {l : Finset Nat}

theorem SpanDrop.project_far (h : SpanDrop q z b) (hi : SpanPoint z i) :
    b*a (q*i-2*z)<6*a (q*i) ∧ b*a (q*(2*i))<6*a (q*(2*i)+4*z) := by
  obtain ⟨hp,hz,hq,hf⟩ := h
  obtain ⟨_,d,hd,ho,hl,hu,hk⟩ := span_point_shift hz hq hi
  obtain ⟨hi,_,r,hr,ho',rfl⟩ := hi
  have h₁ := hp.project_rise hr hi (by omega) (.inr ho') hf hd (.inr ho) hk hl
  rw [Nat.mul_left_comm q 2]
  refine ⟨?_,Nat.lt_of_lt_of_le h₁ (Nat.mul_le_mul_left _ (term_mono (by omega)))⟩
  have h₂ := Nat.le_mul_of_pos_right q hi
  have h₃ : 2<d := by
    by_contra! he
    have := Nat.mul_le_mul_right (r*i-1) he
    omega
  have h₄ := Nat.sub_mul d 2 (r*i-1)
  have h₅ := hp.project_fall hr hi (by omega) (.inr ho') hf (by omega : 0<d-2)
    (.inr (by omega)) (by omega)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono (by omega))) h₅

theorem SpanDrop.cover (h : SpanDrop q z b) (hq : 8*z≤q)
    (hl : ∀ j∈l, (SpanPoint z j ∨ ∃ r, SpanPoint z r ∧ j=2*r) ∧ i<j ∧ j<k)
    (hk : i<k) : b^l.card*a (q*i)≤6^l.card*a (q*k-2*z) := by
  induction l using Finset.strongInductionOn generalizing k with
  | _ l ih =>
    by_cases hl' : l.Nonempty
    · let m := l.max' hl'
      have hm : m∈l := l.max'_mem _
      obtain ⟨hp,hh,hk'⟩ := hl m hm
      have h₀ : b*a (q*m-2*z)≤6*a (q*m+4*z) := by
        rcases hp with hp|⟨r,hp,he⟩
        · exact Nat.le_trans (h.project_far hp).1.le (Nat.mul_le_mul_left _ (term_mono (by omega)))
        rw [he]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega))) (h.project_far hp).2.le
      have h₁ : ∀ j∈l.erase m, (SpanPoint z j ∨ ∃ r, SpanPoint z r ∧ j=2*r) ∧ i<j ∧ j<m := by
        intro j hj
        obtain ⟨h₂,h₃⟩ := Finset.mem_erase.mp hj
        have h₄ : j≤m := Finset.le_max' l _ h₃
        exact ⟨(hl j h₃).1,(hl j h₃).2.1,by omega⟩
      have h₂ := ih (l.erase m) (Finset.erase_ssubset hm) h₁ hh
      rw [← Finset.card_erase_add_one hm,Nat.pow_succ',@Nat.pow_succ' 6,Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ h₂)
      have ha := Nat.mul_le_mul_left q (show m+1≤k from hk')
      rw [Nat.mul_add,Nat.mul_one] at ha
      have hs := Nat.le_trans h₀ (Nat.mul_le_mul_left _ (term_mono (by omega : q*m+4*z≤q*k-2*z)))
      rw [Nat.mul_left_comm b, Nat.mul_assoc 6, Nat.mul_left_comm 6]
      exact Nat.mul_le_mul_left _ hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hl',Finset.card_empty,Nat.pow_zero,Nat.pow_zero]
    have ha := Nat.mul_le_mul_left q (show i+1≤k from hk)
    rw [Nat.mul_add,Nat.mul_one] at ha
    exact Nat.mul_le_mul_left _ (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.SpanDrop.project_far
#print axioms A211384Rounding.SpanDrop.cover
