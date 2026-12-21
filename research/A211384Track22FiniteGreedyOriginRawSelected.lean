import A211384Track22FiniteGreedyOriginRawContest

/-!
# A repeated side requires at least two private raw multiplier losses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originRawCost (p z b d k : Nat) :=
  d^(primeRows z).card*z^k*originRawTax p z b^2

def OriginRawSet (p z b d k : Nat) (l : Finset Nat) :=
  l⊆originCaps p z ∧ 2≤l.card ∧
    OriginRawContest (originRows p) (originRawLow b p) (originRawHigh b p)
      (originWeight z d k) (originRawTax p z b) l ∧
    ∀ e⊆l,e.card<l.card → ¬OriginRawContest (originRows p) (originRawLow b p)
      (originRawHigh b p) (originWeight z d k) (originRawTax p z b) e

theorem Peak.origin_raw_set (h : Peak p p z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hd : 0<d)
    (hw : originRawCost p z b d k≤slots p p z) :
    ∃ l,OriginRawSet p z b d k l := by
  have h₀ := Nat.zero_lt_of_lt h.base
  have he := (h.step_resets (by omega) (by omega) hs hf).2.1
  have hv : ∏ i∈originCaps p z,originWeight z d k i ≤ d^(primeRows z).card*z^k := by
    unfold originWeight
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hd (Finset.card_filter_le _ _))
      (origin_cap_weight h₀ p k (Finset.Subset.refl _))
  have hu := h.origin_raw_total he b
  have ht : OriginRawContest (originRows p) (originRawLow b p) (originRawHigh b p)
      (originWeight z d k) (originRawTax p z b) (originCaps p z) := by
    unfold OriginRawContest
    apply Nat.lt_of_mul_lt_mul_left (a:=originRawTax p z b)
    have hh := lt_of_le_of_lt (Nat.mul_le_mul_right _
      (le_trans (Nat.mul_le_mul_right _ hv) hw)) hu
    unfold originBoard at hh
    rw [Nat.pow_two] at hh
    convert hh using 1 <;> ac_rfl
  obtain ⟨l,hl,hh,hn⟩ := origin_raw_contest_min ht
  refine ⟨l,hl,?_,hh,hn⟩
  have hm := Finset.card_pos.mpr (hh.member (Nat.pow_pos (origin_raw_fee_pos ..)))
  by_contra! hne
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show l.card=1 by omega)
  have hi := ((origin_caps_iff h₀).mp (hl (Finset.mem_singleton_self i))).1
  have hx := rise_cut_large h.base (fun h=>hc (prime_iff.mp h)) hi
  have hy := h.origin_raw_cell hi.1 hx b
  simp [OriginRawContest] at hh
  exact Nat.not_le_of_gt hh (le_trans hy (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos hd (Nat.pow_pos (Nat.zero_lt_of_lt hi.2.large))))))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_raw_set
