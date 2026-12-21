import A211384Track22FiniteGreedyOriginIntervalsCross

/-!
# The exceptional labels do not cover any later valuation crossing
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_band_first (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q) (hz : 0<z)
    (hl : l⊆primeRows z) (hi : i∈l)
    (hk : max ((originFull z b).factorization t) (originQuadRest p b i t l)≤k) (hh : k<originQuadHit p b i t)
    (hw : k<
      ((l.erase i).lcm (originReduced p q z b)).factorization t) :
    ∃ v∈originBandSlots p q z l i,k∈originBand b t v.1 ∧ k∈originBand b t v.2 := by
  have hp' := Nat.zero_lt_of_lt hp.large
  obtain ⟨j,hj,hne',hd,hx⟩ := origin_rect_other hp' hq hz hl hw
  apply origin_band_cross hp hq hz hl hi (max_le_iff.mp hk).2 hh hj hne' hx
  intro he
  have hv := (prime_rows_iff hz).mp (hl hj)
  have hu : ¬p∣z/j := by
    intro hu
    exact hne (((hv.2.factors p hu).resolve_left (Nat.ne_of_gt hp.large)).trans
      ((hv.2.factors q he).resolve_left (Nat.ne_of_gt hq.large)).symm)
  have hv' := origin_leaf_positive hp' hz (Finset.Subset.trans (Finset.erase_subset i l) hl) b
  rw [originReduced,if_neg hu,if_pos he,
    origin_value_lcm (origin_full_pos hz b) (origin_leaf_point hp' hv.1.1 b)] at hd
  apply Nat.not_le_of_gt hd
  exact le_trans (max_le_max (Nat.le_refl _) (joint_value_dvd (origin_leaf_point hp' hv.1.1 b)
    hv' (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hne',hj⟩)) t)) hk

theorem origin_band_second (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hl : l⊆primeRows z) (hi : i∈l)
    (hk : originQuadRest q b i t l≤k) (hh : k<originQuadHit q b i t)
    (hw : k<((l.erase i).lcm (originReduced p q z b)).factorization t) :
    ∃ v∈originBandSlots q p z l i,k∈originBand b t v.1 ∧ k∈originBand b t v.2 := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  obtain ⟨j,hj,hne,hd,hx⟩ := origin_rect_other hp' hq hz hl hw
  rw [Nat.mul_comm p q] at hx
  apply origin_band_cross hq hp hz hl hi hk hh hj hne hx
  intro he
  have hv := (prime_rows_iff hz).mp (hl hj)
  have hv' := origin_leaf_positive hq' hz (Finset.Subset.trans (Finset.erase_subset i l) hl) b
  rw [originReduced,if_pos he] at hd
  apply Nat.not_le_of_gt hd
  exact le_trans (joint_value_dvd (origin_leaf_point hq' hv.1.1 b)
    hv' (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hne,hj⟩)) t) hk

end A211384Rounding
#print axioms A211384Rounding.origin_band_first
#print axioms A211384Rounding.origin_band_second
