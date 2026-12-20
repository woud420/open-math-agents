import A211384Track22FiniteScaleWidth

/-!
# Keeping the lower endpoints in all but one colour
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem ScaleWidth.roots (h : ScaleWidth p l (k+1)) (hu : 1<p)
    (hh : ∀ i∈l, 0< i ∧ p*i≤z) (hz : 1≤z) (hb : b≤z)
    (hs : ∀ i∈l, ∀ j∈l, i<j → b≤j) :
    (∏ i∈l,Q p i)*a b^k≤a z^(k+1) := by
  obtain ⟨f,hf,hg⟩ := h.color hu (fun i hi=>(hh i hi).1)
  let S := fun i=>l.filter (fun j=>f j=i)
  let P := fun i=>∏ j∈S i,Q p j
  let R := Finset.range (k+1)
  have ha : ∀ i∈l,f i∈R := fun i hi=>Finset.mem_range.mpr (hf i hi)
  have hp : (∏ i∈l,Q p i)=∏ i∈R,P i := (Finset.prod_fiberwise_of_maps_to ha (Q p)).symm
  have ht (t u : Nat) (ht : u≤z) (hm : ∀ i∈S t, u≤ i) : P t*a u≤a z := by
    refine scale_width_chain (fun i hi=>⟨hm i hi,(hh i (Finset.mem_filter.mp hi).1).2⟩) ?_ ht
    intro i hi j hj
    obtain ⟨hi,h₁⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := Finset.mem_filter.mp hj
    exact hg _ hi _ hj (h₁.trans h₂.symm)
  have he : ∃ t∈R, ∀ j∈l, f j≠t → b≤j := by
    by_cases hl : l.Nonempty
    · have hm := l.min'_mem hl
      refine ⟨_,ha _ hm,fun j hj hne=>hs _ hm _ hj ?_⟩
      exact lt_of_le_of_ne (Finset.min'_le l _ hj) (fun h=>hne (congrArg f h.symm))
    exact ⟨0,Finset.mem_range.mpr (by omega),fun _ hi=>False.elim (hl ⟨_,hi⟩)⟩
  obtain ⟨t,he,hl⟩ := he
  have h₁ := ht t 1 hz (fun i hi=>(hh i (Finset.mem_filter.mp hi).1).1)
  rw [show a 1=1 by decide,Nat.mul_one] at h₁
  have h₂ : ∀ u∈R.erase t,P u*a b≤a z := by
    intro u hu
    apply ht u b hb
    intro j hj
    obtain ⟨hj,hf⟩ := Finset.mem_filter.mp hj
    exact hl _ hj (hf ▸ (Finset.mem_erase.mp hu).1)
  have h₃ : (R.erase t).card=k := by rw [Finset.card_erase_of_mem he,Finset.card_range];omega
  have h₄ := Finset.prod_le_prod' h₂
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,h₃] at h₄
  rw [hp,←Finset.mul_prod_erase _ _ he,Nat.mul_assoc,Nat.pow_succ']
  exact Nat.mul_le_mul h₁ h₄

end A211384Rounding
#print axioms A211384Rounding.ScaleWidth.roots
