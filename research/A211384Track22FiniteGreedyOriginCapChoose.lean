import A211384Track22FiniteGreedyOriginCapCore

/-!
# Obtaining a minimum consisting entirely of nonexceptional prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

theorem Peak.origin_cap_choose (h : Peak p p z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : OriginStrip D b) (hb : 0<b) (hd : 0<d)
    (hw : d^(primeRows z).card*z^k*originBranchFee b p p z*originCapsGap p z≤d*slots p p z) :
    ∃ l⊆originCaps p z,OriginBranchSet D b p p z d k l := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hp := h.pair.left
  have hp' := Nat.zero_lt_of_lt hp.large
  obtain ⟨ha,ht,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hu := Nat.mul_lt_mul_of_pos_left (origin_cap_compare hp h.base ha ht) hd
  have hv : OriginQuad (originBranchLeaf D p) (originBranchLeaf D p)
      (originBranchLeaf D (p*p)) (originBranchLeaf D 1) (originWeight z d k)
      (originBranchSpan b (p*p) z*originBranchSpan b 1 z) d (originCaps p z) := by
    have h₁ : ∏ i∈originCaps p z,originWeight z d k i ≤ d^(primeRows z).card*z^k := by
      unfold originWeight
      rw [Finset.prod_mul_distrib,Finset.prod_const]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hd (Finset.card_filter_le _ _))
        (origin_cap_weight hz' p k (Finset.Subset.refl _))
    have h₂ : ∀ q,0<q → (originCaps p z).lcm (originBranchLeaf D q)≤originCapsLcm p z q :=
      fun _ hh'=>Nat.le_of_dvd (origin_caps_lcm_pos hz' p hh')
        (hh.retain hh' hz' (Finset.filter_subset ..)).1
    have h₃ : originCapsLcm p z p≤(originCaps p z).lcm (originBranchLeaf D p)*originBranchSpan b p z :=
      Nat.le_of_dvd (Nat.mul_pos (hh.leaves_pos hp'
        (fun _ hj=>((origin_caps_iff hz').mp hj).1.1.1)) (Nat.pow_pos hb))
        (hh.retain hp' hz' (Finset.filter_subset ..)).2
    have hx := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₁)) hw
    rw [←Nat.mul_assoc d (slots p p z)] at hu
    have hm := lt_of_le_of_lt (Nat.mul_le_mul hx (Nat.mul_le_mul
      (h₂ _ (Nat.mul_pos hp' hp')) (h₂ _ (by decide)))) hu
    have he := lt_of_lt_of_le hm (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₃ h₃)))
    unfold OriginQuad
    apply Nat.lt_of_mul_lt_mul_right (a:=originBranchSpan b p z*originBranchSpan b p z*originCapsGap p z)
    unfold originBranchFee at he
    convert he using 1 <;> ac_rfl
  obtain ⟨l,hl,ht⟩ := origin_quad_min (h.origin_caps_nonempty hz hs hf) hv
  refine ⟨l,hl,Finset.Subset.trans hl (Finset.filter_subset ..),ht.width ?_,ht⟩
  intro i hi
  have hx := ((origin_caps_iff hz').mp (hl hi)).1
  have he := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hx
  have hw' := h.before p p i h.pair he (Nat.mul_lt_mul_of_pos_left hx.1.2.1 (Nat.mul_pos hp' hp'))
  unfold originWeight
  convert Nat.mul_le_mul (Nat.le_mul_of_pos_right d
    (Nat.pow_pos (n:=k) (Nat.zero_lt_of_lt hx.2.large))) (hh.cell hb hp' hp' hx.1 hw') using 1
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_cap_choose
