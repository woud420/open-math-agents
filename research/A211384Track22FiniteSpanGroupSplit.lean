import A211384Track22FiniteSpanGroup

/-!
# The initial segment of at most three quotients
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

theorem span_group_split {b : Nat} (hs : SpanBreak b l)
    (ho : l.Pairwise (· > ·)) :
    l=[] ∨ ∃ l₁ l₂ : List Nat, ∃ x, l=l₁++l₂ ∧ l₁.length≤3 ∧ x∈l₁ ∧
      (∀ d∈l₁, x≤d) ∧ (∀ d∈l₂, b*d≤x) ∧ SpanBreak b l₂ := by
  cases l with
  | nil => exact .inl rfl
  | cons d l =>
    right
    have h₁ := (List.pairwise_cons.mp ho).1
    have h₂ := (List.pairwise_cons.mp ho).2
    by_cases he : ∀ i∈l, b*i≤d
    · exact ⟨[d],l,d,rfl,by simp,.head _,by simp,he,hs.tail⟩
    cases l with
    | nil => exact False.elim (he (by simp))
    | cons i l =>
      have h₃ := (List.pairwise_cons.mp h₂).1
      have h₄ := (List.pairwise_cons.mp h₂).2
      have hi := h₁ i (.head _)
      by_cases hf : ∀ j∈l, b*j≤ i
      · exact ⟨[d,i],l,i,rfl,by simp,.tail _ (.head _),by simp;omega,hf,hs.tail.tail⟩
      cases l with
      | nil => exact False.elim (hf (by simp))
      | cons j l =>
        have hj := h₃ j (.head _)
        have h₅ := (List.pairwise_cons.mp h₄).1
        have hi' : ¬b*i≤d := by
          intro hh
          apply he
          intro m hm
          rcases List.mem_cons.mp hm with rfl|hm
          · exact hh
          exact Nat.le_trans (Nat.mul_le_mul_left b (h₃ _ hm).le) hh
        have hj' : ¬b*j≤ i := by
          intro hh
          apply hf
          intro m hm
          rcases List.mem_cons.mp hm with rfl|hm
          · exact hh
          exact Nat.le_trans (Nat.mul_le_mul_left b (h₅ _ hm).le) hh
        refine ⟨[d,i,j],l,j,rfl,by simp,.tail _ (.tail _ (.head _)),by simp;omega,?_,hs.tail.tail.tail⟩
        intro k hk
        exact ((hs d (.head _) i (.tail _ (.head _)) j (.tail _ (.tail _ (.head _)))
          k (.tail _ (.tail _ (.tail _ hk))) hi hj (h₅ k hk)).resolve_left hi').resolve_left hj'

theorem span_fee_append {l₁ l₂ : List Nat} : fee p (l₁++l₂) = fee p l₁*fee p l₂ := by
  rw [fee,fee,fee,List.map_append,List.prod_append]

end A211384Rounding
#print axioms A211384Rounding.span_group_split
#print axioms A211384Rounding.span_fee_append
