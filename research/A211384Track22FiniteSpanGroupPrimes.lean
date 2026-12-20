import A211384Track22FiniteSpanGroupBound

/-!
# The abstract split translated into a restriction on four consecutive odd prime divisors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

def SpanFourSet (x y : Nat) (l : List Nat) := ∀ d∈l, ∃ p, Factor x p ∧ 2<p ∧ y=p*d

theorem SpanFourSet.tail (h : SpanFourSet x y (d::l)) : SpanFourSet x y l :=
  fun _ hi=>h _ (.tail _ hi)

theorem SpanFourSet.breaks (hl : SpanFourSet x y l) (hy : 0<y)
    (ht : ¬SpanFourDense b x) : SpanBreak b l := by
  intro d hd i hi j hj k hk h₁ h₂ h₃
  obtain ⟨p,fp,hp,ep⟩ := hl d hd
  obtain ⟨r,fr,_,er⟩ := hl i hi
  obtain ⟨s,fs,_,es⟩ := hl j hj
  obtain ⟨t,ft,_,et⟩ := hl k hk
  by_contra! hh
  exact ht ⟨p,r,s,t,fp,fr,fs,ft,hp,span_remove_lt hy ep er h₁,
    span_remove_lt hy er es h₂,span_remove_lt hy es et h₃,
    span_remove_gap hy ep er (by omega),span_remove_gap hy er es (by omega),
    span_remove_gap hy es et (by omega)⟩

theorem SpanFourSet.initial (hl : SpanFourSet x y l) (hy : 0<y)
    (ht : ¬SpanFourDense b x) (hp : Factor x p) (hp' : 2<p) (he : y=p*d)
    (ho : (d::l).Pairwise (· > ·))
    (hh : ∀ i∈l, ¬b*i≤d) :
    l.length≤2 := by
  by_contra! hi
  obtain ⟨i,j,k,w,rfl⟩ : ∃ i j k w, l=i::j::k::w := by
    cases l with
    | nil => simp at hi
    | cons i l =>
      cases l with
      | nil => simp at hi
      | cons j l =>
        cases l with
        | nil => simp at hi
        | cons k l => exact ⟨i,j,k,l,rfl⟩
  have hl' : SpanFourSet x y (d::i::j::k::w) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨p,hp,hp',he⟩
    exact hl _ hu
  have h₁ := List.pairwise_cons.mp ho
  have h₂ := List.pairwise_cons.mp h₁.2
  have h₃ := List.pairwise_cons.mp h₂.2
  have h₄ := hl'.breaks hy ht d (.head _) i (.tail _ (.head _)) j (.tail _ (.tail _ (.head _)))
    k (.tail _ (.tail _ (.tail _ (.head _)))) (h₁.1 _ (.head _)) (h₂.1 _ (.head _))
    (h₃.1 _ (.head _))
  have := hh i (.head _)
  have := hh j (.tail _ (.head _))
  have := hh k (.tail _ (.tail _ (.head _)))
  have := h₁.1 i (.head _)
  have := h₁.1 j (.tail _ (.head _))
  omega

end A211384Rounding
#print axioms A211384Rounding.SpanFourSet.tail
#print axioms A211384Rounding.SpanFourSet.breaks
#print axioms A211384Rounding.SpanFourSet.initial
