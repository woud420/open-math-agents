import A211384Track22FiniteSpanWindowPreRemove

/-!
# Pricing the last three of four binary deletions at an even predecessor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b i j : Nat}

theorem Prior.span_pre_pair (h : Prior n) (hn : 210*x≤n)
    (hk : 0<k) (hm : 1<m) (hw : w≤m) (ho : m≤k) (ha : 2*k≤28*x) (hb : 10*m≤28*x) :
    Q 2 k*Q 2 m*a w≤a (28*x) := by
  have h₁ := Nat.mul_le_mul_left (Q 2 m) (term_mono hw)
  rw [quot] at h₁
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₁)
  by_cases he : 2*m≤k
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono he)) (by rw [quot];exact term_mono ha)
  have h₂ := h.product (by decide : 0<5) (by decide : 0<2) hm (.inl (by decide)) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (positive hk)
  rw [Nat.mul_right_comm,quot]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (term_mono (by omega : 2*k≤5*m)))
    (Nat.le_trans h₂ (Nat.mul_le_mul (term_mono (by omega)) (term_mono ho)))

theorem Prior.span_pre_even_front (h : Prior n) (hn : 210*x≤n)
    (hy : 0<y) (hd : SpanNear x v b (2*y)) (hc : SpanHalf x v) (hv : 0<v)
    (hl : ∀ j∈i::l, Removed 2 y j ∧ 300≤j)
    (hm : l.length≤3) (ho : (i::l).Pairwise (· > ·))
    (hw : w≤ i) (hh : ∀ j∈l, w≤j) :
    fee 2 l*a w≤a (28*x) := by
  obtain ⟨⟨r,hr,hr',er⟩,_⟩ := hl i (.head _)
  have fr : Factor (2*y) r := ⟨hr,Nat.dvd_mul_left_of_dvd ⟨i,er⟩ _⟩
  have hi := (hd.odd hc hv fr hr').1
  have h₀ := hd.1
  have h₁ := Nat.mul_le_mul_right i hi
  cases l with
  | nil => rw [fee_nil,Nat.one_mul];exact term_mono (by omega)
  | cons k l =>
    obtain ⟨⟨s,hs,_,es⟩,hk⟩ := hl k (.tail _ (.head _))
    have fs : Factor (2*y) s := ⟨hs,Nat.dvd_mul_left_of_dvd ⟨k,es⟩ _⟩
    have ho' := List.pairwise_cons.mp ho
    have h₂ := ho'.1 k (.head _)
    have h₃ := span_remove_lt hy er es h₂
    cases l with
    | nil =>
      rw [fee_cons,fee_nil,Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (hh k (.head _))))
        (by rw [quot];exact term_mono (by omega))
    | cons m l =>
      obtain ⟨⟨t,ht,_,et⟩,hp⟩ := hl m (.tail _ (.tail _ (.head _)))
      have ft : Factor (2*y) t := ⟨ht,Nat.dvd_mul_left_of_dvd ⟨m,et⟩ _⟩
      have ho'' := List.pairwise_cons.mp ho'.2
      have h₄ := ho''.1 m (.head _)
      have h₅ := span_remove_lt hy es et h₄
      have h₆ := hd.ordered hc hv fr fs ft (by omega) h₃ h₅
      have h₇ := Nat.mul_le_mul_right m h₆.2.2
      cases l with
      | nil =>
        rw [fee_cons,fee_cons,fee_nil,Nat.mul_one]
        exact h.span_pre_pair hn (by omega) (by omega) (hh m (.tail _ (.head _)))
          (by omega) (by omega) (by omega)
      | cons j l =>
        obtain ⟨⟨u,hu,_,eu⟩,hj⟩ := hl j (.tail _ (.tail _ (.tail _ (.head _))))
        have h₈ := (List.pairwise_cons.mp ho''.2).1 j (.head _)
        have h₉ := span_remove_lt hy et eu h₈
        have h₁₀ := h.span_pre_triple hn (by omega : 2*y<105*x) hs ht hu h₆.2.1 h₅ h₉
          es et eu hj
        have h₁₁ : l=[] := List.length_eq_zero_iff.mp
          (by simp only [List.length_cons] at hm;omega)
        rw [h₁₁,fee_cons,fee_cons,fee_cons,fee_nil,Nat.mul_one,← Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono
          (hh j (.tail _ (.tail _ (.head _)))))) h₁₀

end A211384Rounding
#print axioms A211384Rounding.Prior.span_pre_pair
#print axioms A211384Rounding.Prior.span_pre_even_front
