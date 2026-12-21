import A211384Track22FiniteGreedyOriginBranchCompare

/-!
# The retained obstruction is minimal on at least two prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def OriginBranchSet (D : Nat→Nat) (b p q z d k : Nat) (l : Finset Nat) :=
  l⊆primeRows z ∧ 2≤l.card ∧
    OriginQuadMin (originBranchLeaf D p) (originBranchLeaf D q)
      (originBranchLeaf D (p*q)) (originBranchLeaf D 1)
      (originWeight z d k) (originBranchSpan b (p*q) z*originBranchSpan b 1 z) d l

theorem Peak.origin_branch_choose (h : Peak p q z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : OriginStrip D b) (hb : 0<b)
    (hd : 0<d) (hw : d^(primeRows z).card*z^k*originBranchFee b p q z≤d*slots p q z) :
    ∃ l,OriginBranchSet D b p q z d k l := by
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨ha,ht,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  have hu := Nat.mul_lt_mul_of_pos_left (hh.compare hb h.pair.left h.pair.right h.base ha ht hc) hd
  have hv : OriginQuad (originBranchLeaf D p) (originBranchLeaf D q)
      (originBranchLeaf D (p*q)) (originBranchLeaf D 1) (originWeight z d k)
      (originBranchSpan b (p*q) z*originBranchSpan b 1 z) d (primeRows z) := by
    unfold OriginQuad
    have ht := le_trans (Nat.mul_le_mul_right _ (origin_all_weight hz' d k)) hw
    apply Nat.lt_of_mul_lt_mul_right (a:=originBranchSpan b p z*originBranchSpan b q z)
    rw [←Nat.mul_assoc d (slots p q z)] at hu
    have hm := lt_of_le_of_lt (Nat.mul_le_mul_right _ ht) hu
    unfold originBranchFee at hm
    convert hm using 1 <;> ac_rfl
  obtain ⟨l,hl,ht⟩ := origin_quad_min ((h.origin_caps_nonempty hz hs hf).mono
    (Finset.filter_subset ..)) hv
  refine ⟨l,hl,ht.width ?_,ht⟩
  intro i hi
  have hx := (prime_rows_iff hz').mp (hl hi)
  have he := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hx
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hw' := h.before p q i h.pair he (Nat.mul_lt_mul_of_pos_left hx.1.2.1 (Nat.mul_pos hp hq))
  unfold originWeight
  convert Nat.mul_le_mul (Nat.le_mul_of_pos_right d
    (Nat.pow_pos (n:=k) (Nat.zero_lt_of_lt hx.2.large))) (hh.cell hb hp hq hx.1 hw') using 1
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_branch_choose
