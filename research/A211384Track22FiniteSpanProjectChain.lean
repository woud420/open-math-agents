import A211384Track22FiniteSpanProjectSeparate

/-!
# Removing the single lower endpoint of a ternary overlap
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {i j : Nat}

theorem span_project_ternary_chain (hl : ∀ i∈l, 1< i ∧ 3*i≤k)
    (ho : l.Pairwise (· > ·)) (hk : 2≤k)
    (hs : ∀ i∈l, ∀ j∈l, j< i → 3*j≤ i) : fee 3 l*a 2≤a k := by
  induction l generalizing k with
  | nil => rw [fee_nil,Nat.one_mul];exact term_mono hk
  | cons d l ih =>
    have h₀ := hl d (.head _)
    obtain ⟨ho,ho'⟩ := List.pairwise_cons.mp ho
    apply span_sparse_third_one h₀.2
    exact ih (fun j hj=>⟨(hl j (.tail _ hj)).1,hs d (.head _) j (.tail _ hj) (ho j hj)⟩)
      ho' h₀.1 (fun _ hi _ hj=>hs _ (.tail _ hi) _ (.tail _ hj))

theorem span_project_ternary_remove (ho : l.Pairwise (· > ·)) (hd : d∈l) :
    ∃ w : List Nat, fee 3 l=Q 3 d*fee 3 w ∧ w.Pairwise (· > ·) ∧
      ∀ i∈w, i∈l ∧ i≠d := by
  induction l with
  | nil => simp at hd
  | cons i l ih =>
    obtain ⟨hi,ho'⟩ := List.pairwise_cons.mp ho
    rcases List.mem_cons.mp hd with rfl|hd'
    · exact ⟨l,fee_cons _ _,ho',fun j hj=>⟨.tail _ hj,ne_of_lt (hi _ hj)⟩⟩
    obtain ⟨w,he,hw,h₁⟩ := ih ho' hd'
    refine ⟨i::w,by rw [fee_cons,fee_cons,he,Nat.mul_left_comm],
      List.pairwise_cons.mpr ⟨fun j hj=>hi _ (h₁ j hj).1,hw⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ⟨.head _,ne_of_gt (hi _ hd')⟩
    exact ⟨.tail _ (h₁ j hj).1,(h₁ j hj).2⟩

theorem SpanOddSet.overlap (hl : SpanOddSet 3 v l) (hv : 100≤v)
    (hi : i∈l) (hj : j∈l) (hh : j< i) (hu : i<3*j) :
    ∃ t u, SpanTernary (3*v) t u ∧ 2*v=u*j := by
  obtain ⟨t,ft,ht,ei,_⟩ := hl.entry (by decide) (by omega) hi
  obtain ⟨u,fu,_,ej,_⟩ := hl.entry (by decide) (by omega) hj
  refine ⟨t,u,⟨ft,fu,ht,span_remove_lt (by omega) ei ej hh,?_⟩,ej⟩
  by_contra! hs
  have := span_room_le (by omega : 0<t) ei ej (by omega : 3*t≤1*u)
  omega

theorem SpanOddSet.ternary_same (hl : SpanOddSet 3 v l) (hv : 100≤v)
    (hc : SpanCeiling (3*v) 2) (hf : SpanFriend (3*v) p r) (hp : r<p)
    (hi : i∈l) (hj : j∈l) (hh : j< i) (hu : i<3*j)
    (hx : x∈l) (hy : y∈l) (hh' : y<x) (hu' : x<3*y) : j=y := by
  obtain ⟨t,u,h₁,ej⟩ := hl.overlap hv hi hj hh hu
  obtain ⟨t',u',h₂,ey⟩ := hl.overlap hv hx hy hh' hu'
  have h₃ := h₁.same h₂ hc ⟨threePrime,v,rfl⟩ hf hp
  have h₄ := h₁.2.2.1
  have h₅ := h₁.2.2.2.1
  exact Nat.mul_left_cancel (by omega : 0<u) (by rw [←ej,h₃,←ey])

end A211384Rounding
#print axioms A211384Rounding.span_project_ternary_chain
#print axioms A211384Rounding.span_project_ternary_remove
#print axioms A211384Rounding.SpanOddSet.ternary_same
