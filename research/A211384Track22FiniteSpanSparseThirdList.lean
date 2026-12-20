import A211384Track22FiniteSpanSparseThird

/-!
# A list bound for tripling on arbitrarily many sparse pairs
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

theorem Prior.span_sparse_third_list (h : Prior n) (hs : SpanTripleSparse l)
    (ho : l.Pairwise (· > ·)) (hk : 1<k) (hn : k<n) (ha : SpanTripleAllow k l) :
    fee 3 l*a 2 ≤ a k := by
  induction l using List.twoStepInduction generalizing k with
  | nil => rw [fee_nil,Nat.one_mul];exact term_mono hk
  | singleton d =>
    obtain ⟨hd,hl⟩ := ha.1 d (.head _)
    exact span_sparse_third_one hl (by rw [fee_nil,Nat.one_mul];exact term_mono hd)
  | cons_cons d m l ih₁ ih₂ =>
    obtain ⟨hd,hd'⟩ := ha.1 d (.head _)
    obtain ⟨hm,hm'⟩ := ha.1 m (.tail _ (.head _))
    have hmd := (List.pairwise_cons.mp ho).1 m (.head _)
    have hm'₁ := (List.pairwise_cons.mp ho).2
    have hm'₂ := (List.pairwise_cons.mp hm'₁).2
    by_cases he : 3*m≤d
    · apply span_sparse_third_one hd'
      apply ih₂ m hs.tail hm'₁ hd (by omega)
      apply hs.after ho
      intro i hi
      refine ⟨(ha.1 i (.tail _ hi)).1,?_⟩
      rcases List.mem_cons.mp hi with rfl|hl
      · exact he
      have hh := (List.pairwise_cons.mp hm'₁).1 i hl
      omega
    apply h.span_sparse_third_two hd hmd
      (ha.2 d (.head _) m (.tail _ (.head _)) hmd (by omega)) hn
    apply ih₁ hs.tail.tail hm'₂ hm (by omega)
    apply hs.tail.after hm'₁
    intro i hi
    refine ⟨(ha.1 i (.tail _ (.tail _ hi))).1,?_⟩
    have him := (List.pairwise_cons.mp hm'₁).1 i hi
    have hi' := hs d (.head _) m (.tail _ (.head _)) i (.tail _ (.tail _ hi)) him hmd
    omega

end A211384Rounding
#print axioms A211384Rounding.Prior.span_sparse_third_list
