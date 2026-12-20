import A211384Track22FiniteSpanGroupOddDvd

/-!
# Extending the split to a virtual first endpoint
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem SpanOddSet.extend (hl : SpanOddSet p v l) (hp : IsPrime p) (hh : 2<p)
    (hv : 0<v) (ho : l.Pairwise (· > ·)) (ht : ¬SpanFourDense b (p*v)) :
    (2*v::l).Pairwise (· > ·) ∧ SpanBreak b (2*v::l) := by
  have h₁ : ∀ i∈l, i<2*v := by
    intro i hi
    obtain ⟨r,_,hr,he,_⟩ := hl.entry hh hv hi
    have := Nat.mul_le_mul_right i (by omega : 2≤r)
    omega
  refine ⟨List.pairwise_cons.mpr ⟨h₁,ho⟩,?_⟩
  intro d hd i hi j hj k hk h₂ h₃ h₄
  have h₅ : d≤2*v := by
    rcases List.mem_cons.mp hd with rfl|hd
    · omega
    exact (h₁ _ hd).le
  have hi' : i∈l := (List.mem_cons.mp hi).resolve_left (by omega)
  have hj' : j∈l := (List.mem_cons.mp hj).resolve_left (by omega)
  have hk' : k∈l := (List.mem_cons.mp hk).resolve_left (by omega)
  have hy : 0<2*v := by omega
  rcases List.mem_cons.mp hd with rfl|hd
  · obtain ⟨r,fr,hr,er,_⟩ := hl.entry hh hv hi'
    obtain ⟨s,fs,_,es,_⟩ := hl.entry hh hv hj'
    obtain ⟨t,ft,_,et,_⟩ := hl.entry hh hv hk'
    by_contra! hn
    exact ht ⟨p,r,s,t,⟨hp,v,rfl⟩,fr,fs,ft,hh,hr,span_remove_lt hy er es h₃,
      span_remove_lt hy es et h₄,Nat.lt_of_lt_of_le
        (span_remove_gap hy (Nat.one_mul _).symm er (by omega))
        (Nat.mul_le_mul_left b (by omega)),span_remove_gap hy er es (by omega),
        span_remove_gap hy es et (by omega)⟩
  have hs : SpanFourSet (p*v) (2*v) l := by
    intro i hi
    obtain ⟨r,fr,hr,er,_⟩ := hl.entry hh hv hi
    exact ⟨r,fr,by omega,er⟩
  exact hs.breaks hy ht d hd i hi' j hj' k hk' h₂ h₃ h₄

end A211384Rounding
#print axioms A211384Rounding.SpanOddSet.extend
