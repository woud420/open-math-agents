import A211384Track22FiniteSpanArchSumBand

/-!
# Double the price of a cluster by rescaling the cluster itself
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b B i j : Nat} {e l : Finset Nat}

theorem SpanFall.arch_copy (h : SpanFall q z) (hq : 24*B^2≤q)
    (hl : ∀ d∈l, SpanGridPoint z B d ∧ SpanPoint z d ∧ i≤d ∧ d≤k ∧
      ∃ c, SpanGridPoint z B c ∧ SpanPoint z c ∧ d=t*c)
    (hi : i∈l) (hk : k∈l) (hi' : i<k)
    (hu : 50*z≤q*u) (ht : 0<t) (he : i=t*u) (he' : k=t*v)
    (hw : 5*k≤7*i) (hb : SpanPoint z j) (hy : j≤2*i) (hj : 3*(k+u)≤2*j) :
    a (z-1)^(2*l.card-1)<6^(2*l.card-1)*Q 2 z := by
  let f := fun d=>d/t
  have hf : ∀ d∈l,t*f d=d := by
    intro d hd
    obtain ⟨c,_,_,rfl⟩ := (hl d hd).2.2.2.2
    exact Nat.mul_div_cancel' (Nat.dvd_mul_right t c)
  have hf' : Set.InjOn f l := fun d hd b hb hdb=>by rw [←hf d hd,hdb,hf b hb]
  have hc : ∀ d∈l.image f, SpanGridPoint z B d ∧ SpanPoint z d ∧ u≤d ∧ d≤v := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨_,_,hc',hc'',b,hb,hb',rfl⟩ := hl c hc
    unfold f
    rw [Nat.mul_div_cancel_left _ ht]
    exact ⟨hb,hb',Nat.le_of_mul_le_mul_left (by rw [←he];exact hc') ht,
      Nat.le_of_mul_le_mul_left (by rw [←he'];exact hc'') ht⟩
  have hl' : ∀ d∈(l.erase i).erase k, SpanGridPoint z B d ∧
      (SpanPoint z d ∨ ∃ r, SpanPoint z r ∧ d=2*r) ∧ i<d ∧ d<k := by
    intro d hd
    obtain ⟨hd',hd⟩ := Finset.mem_erase.mp hd
    obtain ⟨hd'',hd⟩ := Finset.mem_erase.mp hd
    obtain ⟨hd₁,hd₂,hd₃,hd₄,_⟩ := hl d hd
    exact ⟨hd₁,.inl hd₂,by omega,by omega⟩
  have h₁ : u≤v := Nat.le_of_mul_le_mul_left (by rw [←he,←he'];omega) ht
  have h₂ : 5*v≤7*u := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_left_comm t 5,Nat.mul_left_comm t 7,←he,←he'];exact hw) ht
  have h₃ := h.arch_sum_band hq hl' (hl _ hi).1 (hl _ hk).1 hi' hc hu h₁ h₂
    (hl _ hi).2.1 hb hy hj
  have h₄ := Finset.card_erase_add_one hi
  have h₅ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨by omega,hk⟩ : k∈l.erase i)
  rwa [Finset.card_image_of_injOn hf',show ((l.erase i).erase k).card+(l.card+1)=2*l.card-1 by omega] at h₃

end A211384Rounding
#print axioms A211384Rounding.SpanFall.arch_copy
