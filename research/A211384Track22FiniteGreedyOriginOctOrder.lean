import A211384Track22FiniteGreedyOriginOctLift

/-!
# The smaller prime factors account for a proportional share of the base product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S T : Finset Nat}

theorem origin_oct_order {f : Nat→Nat} (hs : S⊆T)
    (hh : ∀ i∈S,∀ j∈T \ S,f j≤f i) :
    (∏ i∈T,f i)^S.card≤(∏ i∈S,f i)^T.card := by
  have h₁ : (∏ j∈T \ S,f j)^S.card≤(∏ i∈S,f i)^(T \ S).card := by
    rw [←Finset.prod_const,←Finset.prod_pow S]
    exact Finset.prod_le_prod' fun i hi=>Finset.prod_le_pow_card _ _ _ (hh _ hi)
  rw [←Finset.prod_sdiff (f:=f) hs,Nat.mul_pow]
  apply le_trans (Nat.mul_le_mul_right _ h₁)
  rw [←Nat.pow_add,Finset.card_sdiff_of_subset hs,Nat.sub_add_cancel (Finset.card_le_card hs)]

def originOctBand (z b : Nat) := z.primeFactors.filter (·≤b)

theorem origin_oct_band (z b : Nat) :
    (∏ r∈z.primeFactors,a (z/r))^(originOctBand z b).card≤
      (∏ r∈originOctBand z b,a (z/r))^z.primeFactors.card := by
  apply origin_oct_order (Finset.filter_subset ..)
  intro i hi j hj
  obtain ⟨hi,h₁⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,h₂⟩ := Finset.mem_sdiff.mp hj
  have hl : b<j := Nat.lt_of_not_ge fun h=>h₂ (Finset.mem_filter.mpr ⟨hj,h⟩)
  exact term_mono (Nat.div_le_div_left (by omega) (Nat.mem_primeFactors.mp hi).1.pos)

end A211384Rounding
#print axioms A211384Rounding.origin_oct_order
#print axioms A211384Rounding.origin_oct_band
