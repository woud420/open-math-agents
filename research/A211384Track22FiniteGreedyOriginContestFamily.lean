import A211384Track22FiniteGreedyOriginContestCut

/-!
# A weighted family of deletion rows with private losses and shared gains
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originCutPrice (p z b d k : Nat) := 4*originToll p z b*
  ((originToll p z b*d)^(originCaps p z).card*z^k)

def OriginCut (b p z d k : Nat) (l : Finset Nat) :=
  l⊆originCaps p z ∧ l.Nonempty ∧
  ∀ i∈l,
    originToll p z b*(d*(z/i)^k)*(∏ j∈originPrivate (originRows p) l i,originHigh b p j)
      < ∏ j∈originPrivate (originRows p) l i,originLow b p j ∧
    d*(z/i)^k*(∏ j∈originOverlap (originRows p) l i,originLow b p j)
      < ∏ j∈originOverlap (originRows p) l i,originHigh b p j

theorem Peak.origin_cut_family (h : Peak p p z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hm : OriginLaminar (p*p*z) b) (hb : 0<b) (hw : originCutPrice p z b d k≤a (z-1)) :
    ∃ l,OriginCut b p z d k l := by
  have h₀ := Nat.zero_lt_of_lt h.base
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  let W := fun i=>originToll p z b*(d*(z/i)^k)
  have hv : ∏ i∈originCaps p z,W i ≤ (originToll p z b*d)^(originCaps p z).card*z^k := by
    unfold W
    simp_rw [←Nat.mul_assoc]
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    exact Nat.mul_le_mul_left _ (origin_cap_weight h₀ p k (Finset.Subset.refl _))
  have ht : OriginContest (originRows p) (originLow b p) (originHigh b p) W (originCaps p z) :=
    h.origin_board_total hm hb (h.step_resets (by omega) (by omega) hs hf).2.1 hh
      (le_trans (Nat.mul_le_mul_left _ hv) hw)
  obtain ⟨l,hl,he,hn⟩ := origin_contest_min ht
  refine ⟨l,hl,he.member,?_⟩
  intro i hi
  have hu := ((origin_caps_iff h₀).mp (hl hi)).1
  have hl' := rise_cut_large h.base (fun h=>hc (prime_iff.mp h)) hu
  exact he.both hi (hn _ (Finset.erase_subset ..) (Finset.card_erase_lt_of_mem hi)) rfl
    (h.origin_parallel_row hm hb hu.1 hl')
    (fun _ hj=>origin_pure_pos (Nat.mul_pos hp (origin_rows_pos hj)) _)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_cut_family
