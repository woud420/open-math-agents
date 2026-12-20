import A211384Track22FiniteSpanGridRows

/-!
# Two projected jumps per short odd divisor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat} {e : Finset Nat}

theorem span_rows_make (hz : 0<z)
    (he : ∀ r∈e, SpanOddDiv z r ∧ r≤B) :
    ∃ l : Finset Nat, l.card=2*e.card ∧ ∀ j∈l, SpanRow z B j ∧ j<z := by
  let l := e.image (fun r => z/r)
  have hi : Set.InjOn (fun r=>z/r) e := by
    intro r hr s hs hh
    have h₀ := (he r hr).1
    have h₁ := (he s hs).1
    change z/r=z/s at hh
    exact Nat.mul_right_cancel (h₁.point hz).1 (by rw [← hh,Nat.mul_div_cancel' h₀.2.2,
      hh,Nat.mul_div_cancel' h₁.2.2])
  have h₀ : ∀ i∈l, SpanPoint z i ∧ SpanRow z B i ∧ SpanRow z B (2*i) := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₀,h₁⟩ := he _ hr
    have h₂ := Nat.mul_div_cancel' h₀.2.2
    exact ⟨h₀.point hz,⟨r,h₀,h₁,.inl h₂⟩,
      ⟨r,h₀,h₁,.inr (by rw [Nat.mul_left_comm r 2,h₂])⟩⟩
  have h₁ : Set.InjOn (fun i=>2*i) l := by
    intro r _ s _ hh
    exact Nat.mul_left_cancel (by decide : 0<2) hh
  have h₂ : Disjoint l (l.image (fun i=>2*i)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hj
    exact (h₀ _ hi).1.disjoint (h₀ _ hj').1 rfl
  refine ⟨l∪l.image (fun i=>2*i),?_,?_⟩
  · rw [Finset.card_union_of_disjoint h₂, Finset.card_image_of_injOn h₁]
    unfold l
    rw [Finset.card_image_of_injOn hi]
    omega
  intro j hj
  have h₃ : SpanRow z B j := by
    rcases Finset.mem_union.mp hj with hi|hi
    · exact (h₀ _ hi).2.1
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hi
    exact (h₀ _ hj').2.2
  exact ⟨h₃,h₃.top hz⟩

theorem SpanFall.rows_all (h : SpanFall q z) (hq : 24*B^2≤q) (hb : 2^k≤B)
    (he : ∀ r∈e, SpanOddDiv z r ∧ r≤B) :
    a (z-1)^(2*e.card)*(Q 2 (z-1)^k*a z)≤6^(2*e.card)*a (q*z-1) := by
  have hz := h.2.1
  have hb' := Nat.two_pow_pos k
  obtain ⟨l,hl,hl'⟩ := span_rows_make (by omega : 0<z) he
  have h₀ := h.rows hq hb hl' ⟨1,by decide,by omega,.inl (by omega)⟩ (Nat.le_refl z)
  rw [hl] at h₀
  exact Nat.le_trans h₀ (Nat.mul_le_mul_left _ (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.span_rows_make
#print axioms A211384Rounding.SpanFall.rows_all
