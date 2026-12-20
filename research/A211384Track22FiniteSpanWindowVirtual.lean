import A211384Track22FiniteSpanWindowFront

/-!
# Using the least odd prime as an additional deletion
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem span_virtual (hp : Factor x p) (hh : 2<p) (hy : 0<y)
    (he : ∀ i∈l, ∃ r, Factor x r ∧ p<r ∧ y=r*i ∧ 1< i)
    (ho : l.Pairwise (· > ·)) (ht : ¬SpanWindow b x)
    (hd : ∀ i∈l, i<y/p) :
    (y/p::l).Pairwise (· > ·) ∧ SpanSkip b (y/p::l) := by
  refine ⟨List.pairwise_cons.mpr ⟨hd,ho⟩,?_⟩
  intro d hd' i hi j hj k hk h₂ h₃ h₄
  have h₅ : d≤y/p := by
    rcases List.mem_cons.mp hd' with rfl|hd'
    · exact Nat.le_refl _
    exact (hd _ hd').le
  have hi' : i∈l := (List.mem_cons.mp hi).resolve_left (by omega)
  have hj' : j∈l := (List.mem_cons.mp hj).resolve_left (by omega)
  have hk' : k∈l := (List.mem_cons.mp hk).resolve_left (by omega)
  rcases List.mem_cons.mp hd' with rfl|hd'
  · obtain ⟨r,fr,hr,er,_⟩ := he i hi'
    obtain ⟨s,fs,_,es,_⟩ := he j hj'
    obtain ⟨t,ft,_,et,_⟩ := he k hk'
    have h₆ : b*p≤t := Nat.le_of_not_gt fun hh'=>ht
      ⟨p,r,s,t,hp,fr,fs,ft,hh,hr,span_remove_lt hy er es h₃,
        span_remove_lt hy es et h₄,hh'⟩
    apply (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr
    rw [Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right k h₆) (Nat.le_of_eq et.symm)
  have hs : SpanFourSet x y l := by
    intro i hi
    obtain ⟨r,fr,hr,er,_⟩ := he i hi
    exact ⟨r,fr,by omega,er⟩
  exact hs.skip hy ht d hd' i hi' j hj' k hk' h₂ h₃ h₄

theorem span_virtual_lt (hp : 2<p) (hp' : p*p<y) (hr : p<r)
    (hy : y=r*d) : d<y/p := by
  apply (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr
  by_cases hd : d<p
  · exact Nat.le_trans (Nat.mul_le_mul_right p hd) hp'.le
  rw [Nat.succ_mul,Nat.mul_comm d p]
  have h₁ := Nat.mul_le_mul_right d hr
  rw [Nat.succ_mul] at h₁
  omega

end A211384Rounding
#print axioms A211384Rounding.span_virtual
#print axioms A211384Rounding.span_virtual_lt
