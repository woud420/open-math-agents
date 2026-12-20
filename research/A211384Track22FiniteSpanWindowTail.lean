import A211384Track22FiniteSpanWindowFiveAll

/-!
# Four ternary deletions at a time away from the two smallest supports
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b i j : Nat}

theorem SpanFiveSkip.division (h : SpanFiveSkip b (d::l))
    (ho : (d::l).Pairwise (· > ·)) :
    ∃ front tail : List Nat, d::l=front++tail ∧ 1≤front.length ∧ front.length≤4 ∧
      (∀ i∈tail, b*i≤d) ∧ SpanFiveSkip b tail := by
  cases l with
  | nil => exact ⟨[d],[],rfl,by simp,by simp,by simp,h.tail⟩
  | cons i l =>
    have h₁ := List.pairwise_cons.mp ho
    cases l with
    | nil => exact ⟨[d,i],[],rfl,by simp,by simp,by simp,h.tail.tail⟩
    | cons j l =>
      have h₂ := List.pairwise_cons.mp h₁.2
      cases l with
      | nil => exact ⟨[d,i,j],[],rfl,by simp,by simp,by simp,h.tail.tail.tail⟩
      | cons k l =>
        have h₃ := List.pairwise_cons.mp h₂.2
        have h₄ := List.pairwise_cons.mp h₃.2
        refine ⟨[d,i,j,k],l,rfl,by simp,by simp,?_,h.tail.tail.tail.tail⟩
        intro m hm
        exact h _ (.head _) _ (.tail _ (.head _)) _ (.tail _ (.tail _ (.head _)))
          _ (.tail _ (.tail _ (.tail _ (.head _))))
          _ (.tail _ (.tail _ (.tail _ (.tail _ hm)))) (h₁.1 _ (.head _)) (h₂.1 _ (.head _))
          (h₃.1 _ (.head _)) (h₄.1 _ hm)

theorem span_tail_charge (h : SpanFiveSkip (58^4) (d::l))
    (ho : (d::l).Pairwise (· > ·)) : spanCharge 3 (d::l)≤41*d := by
  cases l with
  | nil => simp only [spanCharge];omega
  | cons i l =>
    have h₁ := List.pairwise_cons.mp ho
    have hi := h₁.1 i (.head _)
    cases l with
    | nil => simp only [spanCharge];omega
    | cons j l =>
      have h₂ := List.pairwise_cons.mp h₁.2
      have hj := h₂.1 j (.head _)
      cases l with
      | nil => simp only [spanCharge];omega
      | cons k l =>
        have h₃ := List.pairwise_cons.mp h₂.2
        have hk := h₃.1 k (.head _)
        have h₄ := h.charge (p:=3) ho
        simp only [spanCharge] at h₄ ⊢
        omega

end A211384Rounding
#print axioms A211384Rounding.SpanFiveSkip.division
#print axioms A211384Rounding.span_tail_charge
