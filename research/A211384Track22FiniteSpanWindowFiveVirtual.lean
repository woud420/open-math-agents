import A211384Track22FiniteSpanWindowFivePeak

/-!
# The first deletion at an odd base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat} {b : Nat}

theorem span_five_virtual (hp : Factor x p) (hh : 2<p) (hy : 0<y)
    (he : ∀ i∈l, ∃ r, Factor x r ∧ p<r ∧ y=r*i ∧ 1< i)
    (ho : l.Pairwise (· > ·)) (ht : ¬SpanFiveWindow b x)
    (hd : ∀ i∈l, i<y/p) :
    (y/p::l).Pairwise (· > ·) ∧ SpanFiveSkip b (y/p::l) := by
  refine ⟨List.pairwise_cons.mpr ⟨hd,ho⟩,?_⟩
  intro d hd' i hi j hj k hk m hm h₂ h₃ h₄ h₀
  have h₅ : d≤y/p := by
    rcases List.mem_cons.mp hd' with rfl|hd'
    · exact Nat.le_refl _
    exact (hd _ hd').le
  have hi' : i∈l := (List.mem_cons.mp hi).resolve_left (by omega)
  have hj' : j∈l := (List.mem_cons.mp hj).resolve_left (by omega)
  have hk' : k∈l := (List.mem_cons.mp hk).resolve_left (by omega)
  have hm' : m∈l := (List.mem_cons.mp hm).resolve_left (by omega)
  rcases List.mem_cons.mp hd' with rfl|hd'
  · obtain ⟨r,fr,hr,er,_⟩ := he i hi'
    obtain ⟨s,fs,_,es,_⟩ := he j hj'
    obtain ⟨t,ft,_,et,_⟩ := he k hk'
    obtain ⟨u,fu,_,eu,_⟩ := he m hm'
    have h₆ : b*p≤u := Nat.le_of_not_gt fun hh'=>ht
      ⟨p,r,s,t,u,hp,fr,fs,ft,fu,hh,hr,span_remove_lt hy er es h₃,
        span_remove_lt hy es et h₄,span_remove_lt hy et eu h₀,hh'⟩
    apply (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr
    rw [Nat.mul_right_comm]
    exact Nat.le_trans (Nat.mul_le_mul_right m h₆) (Nat.le_of_eq eu.symm)
  have hs : SpanFourSet x y l := by
    intro i hi
    obtain ⟨r,fr,hr,er,_⟩ := he i hi
    exact ⟨r,fr,by omega,er⟩
  exact hs.five_skip hy ht d hd' i hi' j hj' k hk' m hm' h₂ h₃ h₄ h₀


theorem SpanOddSet.single (hl : SpanOddSet p v l) (hp : IsPrime p) (hh : 2<p)
    (hv : 0<v) (he : SpanAbove (p*v) p) (ho : ¬2∣p*v)
    (ha : a (p*v)=modulus (p*v)) (hb : a (2*(p*v))=modulus (2*(p*v))) :
    a (2*(p*v))∣a (2*v)*fee p l := by
  have ht := Nat.mul_pos (by omega : 0<p) hv
  have hm : multiplier (p*v)=1 := by
    apply Nat.eq_of_mul_eq_mul_right (modulus_pos (p*v))
    rw [multiplier_eq (by omega),Nat.one_mul,ha]
  rw [hb]
  have h₁ := (hl.bucket hp he).single (v:=1) (by decide) (by omega)
    (fun y hy=>False.elim (ho ⟨y,hy⟩))
  rwa [hm,Nat.one_mul] at h₁

end A211384Rounding
#print axioms A211384Rounding.span_five_virtual
#print axioms A211384Rounding.SpanOddSet.single
