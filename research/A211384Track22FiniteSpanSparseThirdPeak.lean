import A211384Track22FiniteSpanSparseThirdPrime

/-!
# A universal triple of odd prime factors at a binary high-slot peak
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_third_sparse (h : Prior n) (hx : 2≤x) (hn : 15*x≤n)
    (ht : ¬SpanThirdDense (15*x))
    (ha : a (15*x)=modulus (15*x)) (hb : a (2*(15*x))=modulus (2*(15*x))) :
    8*a (2*(15*x))≤a (15*x-1)^3 := by
  obtain ⟨l,ho,hl⟩ := span_third_set (by omega : 0<x)
  have h₁ := h.span_sparse_third_list (hl.sparse (by omega) ht)
    ho (by omega) (by omega) (hl.allow (by omega) ht)
  have h₃ := q_pos (by decide : 0<3) (by omega : 0<5*x/2)
  have h₄ := Nat.le_of_dvd (Nat.mul_pos h₃ (Nat.mul_pos (positive (by omega : 0<10*x))
    (fee_pos (by decide) (by omega : 0<10*x) (by
      intro i hi
      obtain ⟨p,hp,hh,he⟩ := (hl i).mp hi
      exact ⟨p,hp,by omega,he⟩)))) (hl.consecutive (by omega) ha hb)
  have h₅ := Nat.mul_le_mul (Nat.le_trans (by decide : 3≤a 2)
    (term_mono (by omega : 2≤5*x/2))) (by decide : 3≤a 2)
  have h₆ := Nat.mul_le_mul (term_mono (by omega : 10*x≤15*x-1))
    (Nat.mul_le_mul (term_mono (by omega : 3*(5*x/2)≤15*x-1)) h₁)
  rw [←quot 3 (5*x/2)] at h₆
  rw [Nat.pow_succ',Nat.pow_two]
  exact Nat.le_trans (Nat.mul_le_mul (Nat.le_trans (by decide) h₅) h₄)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h₆)

theorem Peak.span_third_dense (h : Peak 2 q x) (hx : 26≤x)
    (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hf : (test 2 q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) :
    SpanThirdDense x := by
  rcases h.span_sparse_binary hx hs hf hh with ⟨r,s,t,fr,fs,ft,h₁,h₂,h₃,h₄,h₅⟩|⟨h₁,h₂⟩
  · exact ⟨r,s,t,fr,fs,ft,h₁,h₂,h₃,by omega,by omega⟩
  have h₃ : 15∣x := by omega
  obtain ⟨y,rfl⟩ := h₃
  have hn := Nat.le_mul_of_pos_left (15*y) (by have := h.pair.right.large;omega : 0<2*q)
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  by_contra ht
  exact Nat.not_lt_of_ge (h.before.span_third_sparse (by omega) hn ht ha hb)
    (h.binary_odd_high hx hs hf hh).2

theorem Peak.span_third_earlier (h : Peak 2 q x) (hx : 26≤x) (hc : ¬Nat.Prime x)
    (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) (ht : ¬SpanThirdDense x) :
    FailedComposite 2 q x ∧ Earlier (2*q*x) :=
  h.test_descent hx hc fun hf=>ht (h.span_third_dense hx hs hf hh)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_third_sparse
#print axioms A211384Rounding.Peak.span_third_dense
#print axioms A211384Rounding.Peak.span_third_earlier
