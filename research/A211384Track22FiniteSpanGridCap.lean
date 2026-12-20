import A211384Track22FiniteSpanGridDensity

/-!
# Many local odd divisors force a large product of outer primes
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat}

theorem SpanFall.outer (h : SpanFall q z) (hs : SmallFour z)
    (he : a (2*z)=modulus (2*z)) (hq : 24*B^4≤q)
    (hr : SpanNeighbors z r k) (hk : 3≤k) (hb : r≤B^2)
    (ht : 1<t) (hu : 2*t≤B+2) :
    t^(k+1)≤z ∧ k<z.primeFactors.card := by
  obtain ⟨e,hp,hp',p,h₀,h₁⟩ := h.cluster hs he hq hr hk hb
  have hz := h.2.1
  have hf : ∀ i∈e, Factor z i := fun i hi=>(hp.1 i hi).1
  have h₂ : t^e.card≤spanRoot e := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' (fun i hi=>by have := hp.2 _ h₀ _ hi;omega)
  have h₃ : e⊆z.primeFactors := fun i hi=>Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp (hf i hi).prime,(hf i hi).dvd,by omega⟩
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by omega) hp')
    (Nat.le_trans h₂ (Nat.le_of_dvd (by omega) (span_root_dvd hf))),
      Nat.lt_of_lt_of_le hp' (Finset.card_le_card h₃)⟩

end A211384Rounding
#print axioms A211384Rounding.SpanFall.outer
