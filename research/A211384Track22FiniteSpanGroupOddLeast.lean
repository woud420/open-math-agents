import A211384Track22FiniteSpanGroupOddBase

/-!
# Extending the cluster split to a least prime deletion
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem span_odd_least_extend (hl : ∀ d∈l, Removed p v d) (hp : IsPrime p) (hh : 2<p)
    (he : SpanAbove (p*v) p) (hd' : ¬2∣p*v)
    (hv : 1<v) (hc : ¬IsPrime v) (ho : l.Pairwise (· > ·)) (ht : ¬SpanFourDense b (p*v)) :
    (v::l).Pairwise (· > ·) ∧ SpanBreak b (v::l) := by
  have h₁ : ∀ i∈l, i<v := by
    intro i hi
    obtain ⟨r,_,hr,he,_⟩ := span_odd_remove he hd' hv hc (hl _ hi)
    have := Nat.mul_le_mul_right i (by omega : 2≤r)
    omega
  refine ⟨List.pairwise_cons.mpr ⟨h₁,ho⟩,?_⟩
  intro d hd i hi j hj k hk h₂ h₃ h₄
  have h₅ : d≤v := by
    rcases List.mem_cons.mp hd with rfl|hd
    · omega
    exact (h₁ _ hd).le
  have hi' : i∈l := (List.mem_cons.mp hi).resolve_left (by omega)
  have hj' : j∈l := (List.mem_cons.mp hj).resolve_left (by omega)
  have hk' : k∈l := (List.mem_cons.mp hk).resolve_left (by omega)
  have hy : 0<v := by omega
  rcases List.mem_cons.mp hd with rfl|hd
  · obtain ⟨r,fr,hr,er,_⟩ := span_odd_remove he hd' hv hc (hl _ hi')
    obtain ⟨s,fs,_,es,_⟩ := span_odd_remove he hd' hv hc (hl _ hj')
    obtain ⟨t,ft,_,et,_⟩ := span_odd_remove he hd' hv hc (hl _ hk')
    by_contra! hn
    exact ht ⟨p,r,s,t,⟨hp,d,rfl⟩,fr,fs,ft,hh,hr,span_remove_lt hy er es h₃,
      span_remove_lt hy es et h₄,Nat.lt_of_lt_of_le
        (span_remove_gap hy (Nat.one_mul _).symm er (by omega))
        (Nat.mul_le_mul_left b (by omega)),span_remove_gap hy er es (by omega),
        span_remove_gap hy es et (by omega)⟩
  have hs : SpanFourSet (p*v) v l := by
    intro i hi
    obtain ⟨r,fr,hr,er,_⟩ := span_odd_remove he hd' hv hc (hl _ hi)
    exact ⟨r,fr,by omega,er⟩
  exact hs.breaks hy ht d hd i hi' j hj' k hk' h₂ h₃ h₄

end A211384Rounding
#print axioms A211384Rounding.span_odd_least_extend
