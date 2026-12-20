import A211384Track22FiniteSpanGridThinCount

/-!
# Limit the surviving neighborhoods in terms of the large prime divisors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B i : Nat} {l : Finset Nat}

def spanTailSet (z B : Nat) := z.primeFactors.filter (fun r=>B<r ∧ 2<r)

theorem SpanSheet.tail (h : SpanSheet z l) (hz : 0<z) (B : Nat) :
    (spanFar z B l).card≤(spanTailSet z B).card := by
  let f := fun i=>z/i
  have hh : ∀ i∈spanFar z B l, f i∈spanTailSet z B ∧ f i*i=z ∧ 2<f i := by
    intro i hi
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hi
    obtain ⟨p,hp,hp',he⟩ := (h.1 i).mp hi
    have hi' := (h.2 i hi).1
    have h₀ := hp.large
    have h₁ : z/i=p := by rw [he,Nat.mul_div_cancel _ (by omega)]
    unfold f
    rw [h₁]
    exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨prime_iff.mp hp,⟨i,he⟩,hz.ne'⟩,by omega,by omega⟩,he.symm,by omega⟩
  have hf : Set.InjOn f (spanFar z B l) := by
    intro u hu v hv he
    obtain ⟨_,hu',_⟩ := hh _ hu
    obtain ⟨_,hv',h₀⟩ := hh _ hv
    rw [he] at hu'
    exact Nat.mul_left_cancel (by omega : 0<f v) (hu'.trans hv'.symm)
  rw [←Finset.card_image_of_injOn hf]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact (hh j hj).1

theorem span_tail_pow (hz : 0<z) (B : Nat) :
    (B+1)^(spanTailSet z B).card≤z := by
  have he : ∀ r∈spanTailSet z B, Factor z r := by
    intro r hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1
    exact ⟨prime_iff.mpr hp,hd⟩
  apply Nat.le_trans _ (Nat.le_of_dvd hz (span_root_dvd he))
  rw [←Finset.prod_const]
  exact Finset.prod_le_prod' (fun r hr=>(Finset.mem_filter.mp hr).2.1)

theorem Peak.span_thin_tail (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^4≤q) (ht : 5^t≤B)
    (ht' : 0<t) (hk : 0<m) (hm : (spanTailSet z B).card≤m*t) :
    SpanLocal z (B^2) (2*m+3) := by
  have ha : SpanFall q z := ⟨h,hz,hd⟩
  obtain ⟨l,hl⟩ := span_project_sheet hz (h.high_slot (by omega) hs hf hh).2.1
  obtain ⟨_,he,_⟩ := h.step_resets (by omega) (by omega) hs hf
  exact ha.split_local hq hl ht he ht' hk (Nat.le_trans (hl.tail (by omega) _) hm)

end A211384Rounding
#print axioms A211384Rounding.SpanSheet.tail
#print axioms A211384Rounding.span_tail_pow
#print axioms A211384Rounding.Peak.span_thin_tail
