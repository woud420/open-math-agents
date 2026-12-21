import A211384Track22FiniteOrbitSpanPair

/-!
# Every even square-sized modulus forces two odd primes within a factor of two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_span_must (hx : 1<x) (hh : a (2*x-1)^2<modulus (2*x)) :
    ∃ r s, Factor x r ∧ Factor x s ∧ 2<s ∧ s<r ∧ r<2*s := by
  have hx' : 0<x := by omega
  let l := x.primeFactors.erase 2
  let f := fun s=>x/s
  have hl (s) (hs : s∈l) : IsPrime s ∧ 2<s ∧ 0<f s ∧ s*f s=x := by
    obtain ⟨he,ht⟩ := Finset.mem_erase.mp hs
    obtain ⟨hp,hv,_⟩ := Nat.mem_primeFactors.mp ht
    have := hp.two_le
    exact ⟨prime_iff.mpr hp,by omega,(tie_mass_div ht).1,Nat.mul_div_cancel' hv⟩
  have hf : Set.InjOn f l := by
    intro r hr s hs he
    apply Nat.mul_right_cancel (hl s hs).2.2.1
    rw [←he,(hl r hr).2.2.2,he,(hl s hs).2.2.2]
  have hu : ∀ i∈l.image f, i≥1 ∧ 2*i≤2*x-1 := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_,ht,hv,he⟩ := hl s hs
    have := lt_index (by omega : 1<s) hv
    omega
  by_contra! hn
  have he : ∀ i∈l.image f, ∀ j∈l.image f, i<j → 2*i≤j := by
    intro i hi j hj hij
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hp,_,hv,h₁⟩ := hl r hr
    obtain ⟨hq,ht,_,h₂⟩ := hl s hs
    have h₃ := Nat.mul_lt_mul_of_pos_left hij (by omega : 0<s)
    have h₄ : s<r := Nat.lt_of_mul_lt_mul_right (by omega : s*f r<r*f r)
    have h₅ := hn r s ⟨hp,f r,h₁.symm⟩ ⟨hq,f s,h₂.symm⟩ ht h₄
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<s)
    rw [←Nat.mul_assoc,Nat.mul_comm s,h₂,←h₁]
    exact Nat.mul_le_mul_right _ h₅
  have ht := scale_width_chain hu he (by omega)
  rw [Finset.prod_image hf,show a 1=1 by decide,Nat.mul_one] at ht
  apply not_lt_of_ge _ hh
  rw [Nat.pow_two]
  exact le_trans (orbit_shares_bound twoPrime hx') (Nat.mul_le_mul ht (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.orbit_span_must
