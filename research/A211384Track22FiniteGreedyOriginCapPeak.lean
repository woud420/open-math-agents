import A211384Track22FiniteGreedyOriginCapBudget

/-!
# Repeated sides force a minimum avoiding the repeated-prime deletion after arbitrary suppression
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

theorem origin_cap_avoid (hz : 0<z) (hl : l⊆originCaps p z) (i : Nat) :
    ¬OriginCutHere p z l i := by
  rintro ⟨j,hj,_,he⟩
  have hv := (origin_caps_iff hz).mp (hl hj)
  apply hv.2
  rw [he,Nat.mul_div_cancel _ hv.1.1.1]

theorem Peak.origin_cap_peak (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hu : 72≤jointBits z) (hp : p≤z)
    (hd : OriginStrip D (Nat.lcmUpto (originRateCut z))) :
    ∃ l⊆originCaps p z,OriginBranchSet D (Nat.lcmUpto (originRateCut z))
      p p z (originRate z) (originRateCut z) l := by
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  have hl := h.origin_caps_two (by omega) hn hs hf
  have hv := h.before.origin_caps_margin (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp' hp'))
    h.pair.left h.base ha hl hu
  have he := le_trans (Nat.mul_le_mul_right _ (origin_cap_fee hz hp hu)) hv
  rw [←Nat.mul_pow,Nat.mul_assoc 2] at he
  have hx := (Nat.pow_le_pow_iff_left (by unfold originCapPower;omega : originCapPower z≠0)).mp he
  have hr : 0<originRate z := Nat.two_pow_pos _
  apply h.origin_cap_choose (by omega) hn hs hf hd (Nat.lcmUpto_pos _) hr
  apply le_trans _ (Nat.le_mul_of_pos_left _ hr)
  omega

def OriginCapTrace (D : Nat→Nat) (p z : Nat) (l : Finset Nat) :=
  l⊆originCaps p z ∧ 2≤l.card ∧
    ((∏ i∈l,originBranchCost D p z l i) ∣ originAllBranchTolls D (p*p*z)^2) ∧
    (∀ i∈l,originWeight z (originRate z) (originRateCut z) i *
      (∏ u∈originTipping p l i,D (p*(p*u))) <
      originBranchCost D p z l i * (∏ u∈originTipping p l i,D (p*u))) ∧
    (∀ i∈l,∀ j∈l,i≠j → ∀ u∈originTipping p l i,∀ v∈originTipping p l j,¬u∣v)

theorem Peak.origin_cap_descent (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hu : 72≤jointBits z) (hp : p≤z)
    (hd : OriginStrip D (Nat.lcmUpto (originRateCut z)))
    (he : ∀ l,¬OriginCapTrace D p z l) : FailedComposite p p z ∧ Earlier (p*p*z) := by
  have hz' := Nat.zero_lt_of_lt h.base
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨l,hl,ht⟩ := h.origin_cap_peak hz hn hs hf hh hu hp hd
  exact he l ⟨hl,ht.2.1,origin_branch_total_cost (Nat.zero_lt_of_lt h.pair.left.large) hz' ht.1,
    fun _ hi=>ht.fall hd h.pair.left hz' hi (origin_cap_avoid hz' hl _),
    fun _ hi _ hj hn _ hu _ hv=>origin_till_exclusive hz' ht.1 hi hj hn hu hv⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_cap_peak
#print axioms A211384Rounding.Peak.origin_cap_descent
