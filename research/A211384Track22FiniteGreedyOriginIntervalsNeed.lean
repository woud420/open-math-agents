import A211384Track22FiniteGreedyOriginIntervalsPay

/-!
# A lower bound on the total common-factor cost over all incomparable earlier multiplier pairs
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originPairsAll (x : Nat) :=
  (x.properDivisors ×ˢ x.properDivisors).filter (fun v=>¬v.1∣v.2 ∧ ¬v.2∣v.1)

theorem origin_pairs_all (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i) (l : Finset Nat) :
    originBandSlots p q z l i⊆originPairsAll (p*q*z) := by
  intro v hv
  obtain ⟨hv,_,h₁,h₂⟩ := Finset.mem_filter.mp hv
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp hv
  have hu' := (Nat.mem_divisors.mp hu).1
  have hx : v.1∈(p*q*z).properDivisors := Nat.mem_properDivisors.mpr
    ⟨Nat.dvd_trans hu' (Nat.mul_dvd_mul (Nat.dvd_mul_right ..) hi.2.2),
      lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hp hi.1) hu')
        (Nat.mul_lt_mul_of_le_of_lt (Nat.le_mul_of_pos_right _ hq) hi.2.1 (Nat.mul_pos hp hq))⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hv⟩,h₁,h₂⟩

theorem origin_pairs_subset (hp : 0<p) (hq : 0<q) (hi : CornerIndex z i) (l : Finset Nat) :
    originBandPairs p q z l i⊆originPairsAll (p*q*z) := by
  apply Finset.union_subset (origin_pairs_all hp hq hi l)
  rw [Nat.mul_comm p q]
  exact origin_pairs_all hq hp hi l

theorem origin_pairs_exclusive {l : Finset Nat} {v : Nat × Nat} (_hi : i∈l) (hj : j∈l)
    (hu : v∈originBandSlots p q z l i) (hv : v∈originBandSlots p q z l j) :
    i=j := by
  by_contra h
  have hx := (Finset.mem_filter.mp hu).2.1 j hj (Ne.symm h)
  exact hx (Nat.mem_divisors.mp (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1).1

end A211384Rounding
#print axioms A211384Rounding.origin_pairs_subset
#print axioms A211384Rounding.origin_pairs_exclusive
