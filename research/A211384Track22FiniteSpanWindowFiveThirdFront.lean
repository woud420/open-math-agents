import A211384Track22FiniteSpanWindowFiveThird

/-!
# The three leading odd deletions at a ternary base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l l' : List Nat}

theorem Prior.span_window_five_third (h : Prior n) (hn : 3*v≤n)
    (hv : 100≤v) (hv' : 2∣v) (hf : ¬2310∣3*v) (hg : ¬2730∣3*v)
    (hl : SpanOddSet 3 v l')
    (hm : l.length≤3) (hw : l⊆l') (ho : l.Pairwise (· > ·))
    (hu : u≤2*v) (hu' : ∀ i∈l, u≤ i) :
    fee 3 l*a u*3≤a (3*v-1)*a (v/2) := by
  have hh : 2<3 := by decide
  by_cases he : l.length≤2
  · exact h.span_odd_front (.inl rfl) hv hn hl he hw ho hu hu'
  cases l with
  | nil => simp at he
  | cons i l =>
    obtain ⟨r,fr,hr,er,hi⟩ := hl.entry hh (by omega) (hw (.head _))
    cases l with
    | nil => simp at he
    | cons j l =>
      obtain ⟨s,fs,_,es,hj⟩ := hl.entry hh (by omega) (hw (.tail _ (.head _)))
      have h₄ := (List.pairwise_cons.mp ho).1 j (.head _)
      have hs := span_remove_lt (by omega) er es h₄
      cases l with
      | nil => simp at he
      | cons k l =>
        obtain ⟨t,ft,_,et,_⟩ := hl.entry hh (by omega) (hw (.tail _ (.tail _ (.head _))))
        have h₅ := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 k (.head _)
        have ht := span_remove_lt (by omega) es et h₅
        have h₆ := h.span_third_triple hv hn fr.prime fs.prime ft.prime hr hs ht
          er es et h₄ hv' hf hg
        have h₇ := Nat.mul_le_mul_left (Q 3 j)
          (Nat.le_trans (by decide : 3≤a 2) (term_mono hj))
        have h₈ := Nat.mul_le_mul_left (Q 3 k) (term_mono (hu' k (.tail _ (.tail _ (.head _)))))
        rw [quot] at h₇ h₈
        have h₉ : l=[] := List.length_eq_zero_iff.mp
          (by simp only [List.length_cons] at hm;omega)
        rw [h₉,fee_cons,fee_cons,fee_cons,fee_nil,Nat.mul_one]
        rw [←quot 3 i] at h₆
        apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i))
        exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left (Q 3 i*a i) h₇) h₈) h₆)

end A211384Rounding
#print axioms A211384Rounding.Prior.span_window_five_third
