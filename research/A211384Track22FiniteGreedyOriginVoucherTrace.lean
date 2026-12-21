import A211384Track22FiniteGreedyOriginVoucherSelect

/-!
# Pairwise coprime earlier denominators or collisions at two or more distinct deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginVoucherTrace (p z d k : Nat) (l : Finset Nat) :=
  l⊆originCaps p z ∧ 2≤l.card ∧
    (∀ i∈l,∀ j∈l,i≠j → Nat.Coprime (originVoucher p l i) (originVoucher p l j)) ∧
    ∀ i∈l,originWeight z d k i < originVoucher p l i ∧
      originVoucher p l i ∣ lossDiv p p i*originIntersection p l i^2 ∧
      originIntersection p l i ∣ originAcrossCost p l i

theorem Peak.origin_voucher_trace (h : Peak p p z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hd : 0<d) (hw : d^(primeRows z).card*z^k*originCapsGap p z≤d*slots p p z) :
    ∃ l,OriginVoucherTrace p z d k l := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨l,hl,ht⟩ := h.origin_cap_choose hz hn hs hf origin_identity_strip
    (by decide) hd (k:=k) (by simpa [originBranchFee,originBranchSpan] using hw)
  have hv : ∀ j∈l,0<j := fun _ hj=>((origin_caps_iff hz').mp (hl hj)).1.1.1
  exact ⟨l,hl,ht.2.1,fun _ hi _ hj hn=>origin_voucher_coprime hp hv hi hj hn,
    fun _ hi=>⟨ht.voucher hp hz' hi,origin_voucher_route hp hv hi,origin_across_cost hp hv hi⟩⟩

theorem Peak.origin_voucher_rate (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hu : 72≤jointBits z) :
    ∃ l,OriginVoucherTrace p z (originRate z) (originRateCut z) l := by
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  have hl := h.origin_caps_two (by omega) hn hs hf
  have hv := h.before.origin_caps_margin (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp' hp'))
    h.pair.left h.base ha hl hu
  have he := le_trans (Nat.mul_le_mul_right _ (origin_cap_fee hz (Nat.le_refl _) hu)) hv
  rw [←Nat.mul_pow,Nat.mul_assoc 2] at he
  have hx := (Nat.pow_le_pow_iff_left (by unfold originCapPower;omega : originCapPower z≠0)).mp he
  have hr : 0<originRate z := Nat.two_pow_pos _
  apply h.origin_voucher_trace (by omega) hn hs hf hr
  apply le_trans _ (Nat.le_mul_of_pos_left _ hr)
  have ht : 0<originBranchFee (Nat.lcmUpto (originRateCut z)) z z z := by
    have hm : ∀ q,0<originBranchSpan (Nat.lcmUpto (originRateCut z)) q z :=
      fun _=>Nat.pow_pos (Nat.lcmUpto_pos _)
    exact Nat.mul_pos (Nat.mul_pos (hm _) (hm _)) (Nat.mul_pos (hm _) (hm _))
  apply le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ ht))
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_voucher_trace
#print axioms A211384Rounding.Peak.origin_voucher_rate
