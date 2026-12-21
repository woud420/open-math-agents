import A211384Track22FiniteGreedyOriginIntervals

/-!
# Bounding a valuation by a product of paired common factors on designated multiplier indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset (Nat × Nat)}

def originBandCharge (b : Nat) (v : Nat × Nat) :=
  Nat.gcd (originPure (Nat.lcmUpto b) v.1) (originPure (Nat.lcmUpto b) v.2)

def originBandCost (b : Nat) (l : Finset (Nat × Nat)) := ∏ v∈l,originBandCharge b v

def originBandSum (b t : Nat) (l : Finset (Nat × Nat)) :=
  l.biUnion (fun v=>originBand b t v.1 ∩ originBand b t v.2)

theorem origin_band_cost_pos (b : Nat) (hl : ∀ v∈l,0<v.1) : 0<originBandCost b l :=
  Finset.prod_pos (fun v hv=>Nat.gcd_pos_of_pos_left _ (origin_pure_pos (hl v hv) _))

theorem origin_band_cost (b t : Nat) (hl : ∀ v∈l,0<v.1 ∧ 0<v.2) :
    (originBandSum b t l).card≤(originBandCost b l).factorization t := by
  have hu : ∀ v∈l,originBandCharge b v≠0 := fun v hv=>
    (Nat.gcd_pos_of_pos_left _ (origin_pure_pos (hl v hv).1 (Nat.lcmUpto b))).ne'
  rw [originBandCost,Nat.factorization_prod_apply hu]
  apply le_trans Finset.card_biUnion_le
  apply Finset.sum_le_sum
  intro v hv
  rw [originBandCharge,Nat.factorization_gcd (origin_pure_pos (hl v hv).1 _).ne'
    (origin_pure_pos (hl v hv).2 _).ne',Finsupp.inf_apply]
  apply le_min
  · exact le_trans (Finset.card_le_card Finset.inter_subset_left)
      (origin_band_width (hl v hv).1 b t)
  exact le_trans (Finset.card_le_card Finset.inter_subset_right)
    (origin_band_width (hl v hv).2 b t)

theorem origin_band_pay (hl : ∀ v∈l,0<v.1 ∧ 0<v.2)
    (hh : ∀ k,x≤k → k<y → ∃ v∈l,k∈originBand b t v.1 ∧ k∈originBand b t v.2) :
    y-x≤(originBandCost b l).factorization t := by
  apply le_trans _ (origin_band_cost b t hl)
  rw [←Nat.card_Ico]
  apply Finset.card_le_card
  intro k hk
  obtain ⟨v,hv,h₁,h₂⟩ := hh k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_inter.mpr ⟨h₁,h₂⟩⟩

end A211384Rounding
#print axioms A211384Rounding.origin_band_cost
#print axioms A211384Rounding.origin_band_pay
