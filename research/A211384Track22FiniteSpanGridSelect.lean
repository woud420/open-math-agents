import A211384Track22FiniteSpanGridEnvelope

/-!
# Choosing the cutoff within six to the power of the root degree
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B b : Nat} {l : List Nat}

theorem span_grid_small_first (hx : 0<x) (hp : SpanTariff p b)
    (hz : 0<z) (hk : z≤t^k) (ht' : 1<t)
    (ho : l.Pairwise (· > ·)) (hs : ∀ i∈l,∃ r,Factor z r ∧ x=r*i) :
    ∃ B front tail, t≤B ∧ B≤6^k*t ∧ l=front++tail ∧
      SpanSet z x B front ∧ p*(b*spanCharge p tail)≤x/B := by
  have he : ∃ front tail, l=front++tail ∧ SpanSet z x t front ∧
      ∀ i∈tail, ∃ p, Factor z p ∧ t<p ∧ x=p*i := by
    induction l with
    | nil => exact ⟨[],[],rfl,by simp [SpanSet],by simp⟩
    | cons d l ih =>
      obtain ⟨hd,ho'⟩ := List.pairwise_cons.mp ho
      obtain ⟨p,fp,he⟩ := hs d (.head _)
      by_cases hp : p≤t
      · obtain ⟨front,tail,rfl,hm,h₁⟩ := ih ho' (fun _ hi=>hs _ (.tail _ hi))
        refine ⟨d::front,tail,rfl,?_,h₁⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · exact ⟨p,fp,hp,he⟩
        exact hm i hi
      refine ⟨[],d::l,rfl,by simp [SpanSet],?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|hi'
      · exact ⟨p,fp,by omega,he⟩
      obtain ⟨r,fr,hh⟩ := hs i hi
      exact ⟨r,fr,by have := span_remove_lt hx he hh (hd i hi');omega,hh⟩
  obtain ⟨front,tail,rfl,hm,h₁⟩ := he
  have ho' := (List.pairwise_append.mp ho).2.1
  have h₂ := span_grid_length hz hx ht' ho' (by
    intro i hi
    obtain ⟨p,fp,hp,he⟩ := h₁ i hi
    exact ⟨p,fp,hp.le,he⟩) hk
  obtain ⟨B,l₁,l₂,hb,h₃,rfl,h₄,h₅⟩ :=
    span_grid_envelope (by omega : 0<t) hx hp ho' (fun _ hi=>hs _ (List.mem_append.mpr (.inr hi)))
  refine ⟨B,front++l₁,l₂,hb,Nat.le_trans h₃ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) h₂)),by rw [List.append_assoc],?_,h₅⟩
  intro i hi
  rcases List.mem_append.mp hi with hi|hi
  · obtain ⟨p,fp,hp,he⟩ := hm i hi
    exact ⟨p,fp,by omega,he⟩
  exact h₄ _ hi

end A211384Rounding
#print axioms A211384Rounding.span_grid_small_first
