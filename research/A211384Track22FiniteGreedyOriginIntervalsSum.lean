import A211384Track22FiniteGreedyOriginIntervalsNeed

/-!
# The total paired price charges each ordered pair at most twice
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originBandAll (x b : Nat) := originBandCost b (originPairsAll x)

theorem origin_band_all_pos (hx : 0<x) (b : Nat) : 0<originBandAll x b := by
  apply origin_band_cost_pos
  intro v hv
  exact Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp
    (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1).1 hx

theorem origin_band_half (hp : 0<p) (hq : 0<q) (hz : 0<z) (hl : l⊆primeRows z) (b : Nat) :
    (∏ i∈l,originBandCost b (originBandSlots p q z l i))∣originBandAll (p*q*z) b := by
  have hh : (↑l : Set Nat).PairwiseDisjoint (originBandSlots p q z l) := by
    rw [Finset.pairwiseDisjoint_iff]
    rintro i hi j hj ⟨v,hv⟩
    exact origin_pairs_exclusive hi hj (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2
  unfold originBandAll originBandCost
  rw [←Finset.prod_biUnion hh]
  apply Finset.prod_dvd_prod_of_subset
  intro v hv
  obtain ⟨i,hi,hv⟩ := Finset.mem_biUnion.mp hv
  exact origin_pairs_all hp hq ((prime_rows_iff hz).mp (hl hi)).1 l hv

theorem origin_band_sum (hp : 0<p) (hq : 0<q) (hz : 0<z) (hl : l⊆primeRows z) (b : Nat) :
    (∏ i∈l,originBandBill p q z b l i) ∣ originBandAll (p*q*z) b^2 := by
  rw [Nat.pow_two]
  have hv := origin_band_half hq hp hz hl b
  rw [Nat.mul_comm q p] at hv
  apply Nat.dvd_trans _ (Nat.mul_dvd_mul (origin_band_half hp hq hz hl b) hv)
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  unfold originBandBill originBandPairs originBandCost
  rw [←Finset.prod_union_inter]
  exact Nat.dvd_mul_right ..

theorem OriginRectSet.sum (h : OriginRectSet p q z b d k l) (hp : IsPrime p)
    (hq : IsPrime q) (hne : p≠q) (hz : 0<z) (hd : 0<d) :
    d^l.card*(∏ i∈l,(z/i)^k) < originBandAll (p*q*z) b^6 := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hu : ∀ i∈l,0<originWeight z d k i := fun _ hi=>Nat.mul_pos hd
    (Nat.pow_pos (Nat.zero_lt_of_lt ((prime_rows_iff hz).mp (h.1 hi)).2.large))
  have hv := Finset.prod_lt_prod_of_nonempty hu (fun _ hi=>(h.bill hp hq hne hz hi).2) h.2.2.1
  unfold originWeight at hv
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow (n:=3)] at hv
  rw [show (6:Nat)=2*3 by decide,Nat.pow_mul]
  exact lt_of_lt_of_le hv (Nat.pow_le_pow_left (Nat.le_of_dvd
    (Nat.pow_pos (origin_band_all_pos (Nat.mul_pos (Nat.mul_pos hp' hq') hz) b))
    (origin_band_sum hp' hq' hz h.1 b)) _)

end A211384Rounding
#print axioms A211384Rounding.OriginRectSet.sum
