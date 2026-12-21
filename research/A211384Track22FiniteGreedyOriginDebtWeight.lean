import A211384Track22FiniteGreedyOriginDebtPeak

/-!
# Only positive changes of the exact earlier directional overlap must be charged
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originDebtWeight (p i : Nat) := residual (originDebtQ p i) (originDebtQ p (p*i))
def originDebtCharge (p z : Nat) :=
  originDebtQ p (p*z)*(∏ i∈originCaps p z,originDebtWeight p i)

theorem origin_debt_weight_pos (hp : 0<p) (hi : 0< i) :
    0<originDebtWeight p i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (origin_debt_q_pos hp hi)

theorem Peak.origin_debt_ratio (h : Peak p p z) (hi : CornerIndex z i) (hl : 1< i) :
    OriginRatio (originRawLow 0 p) (originRawHigh 0 p) (originRows p i) (originDebtWeight p i) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hv := h.origin_debt_cell hi hl
  have hx := origin_debt_q_pos hp (Nat.mul_pos hp hi.1)
  have hu := Nat.le_of_dvd (Nat.mul_pos (origin_debt_weight_pos hp hi.1) hx)
    ((residual_spec (origin_debt_q_pos hp hi.1)).mp (Nat.dvd_refl _))
  apply Nat.le_of_mul_le_mul_right _ hx
  apply le_trans hv
  apply le_trans (Nat.mul_le_mul_left _ hu)
  exact le_of_eq (by ac_rfl)

theorem Peak.origin_debt_contest (h : Peak p p z) (he : a (p*z)=modulus (p*z))
    (hd : 0<d) (hw : d^(primeRows z).card*z^k*originDebtCharge p z≤slots p p z*originDebtQ p z) :
    OriginContest (originRows p) (originRawLow 0 p) (originRawHigh 0 p)
      (fun i=>originDebtWeight p i*originWeight z d k i) (originCaps p z) := by
  have hz := Nat.zero_lt_of_lt h.base
  have hv : ∏ i∈originCaps p z,originWeight z d k i ≤ d^(primeRows z).card*z^k := by
    unfold originWeight
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hd (Finset.card_filter_le _ _))
      (origin_cap_weight hz p k (Finset.Subset.refl _))
  have ht := h.origin_debt_total he
  have hx := lt_of_le_of_lt (Nat.mul_le_mul_right _
    (le_trans (Nat.mul_le_mul_right _ hv) hw)) ht
  unfold OriginContest
  rw [Finset.prod_mul_distrib]
  apply Nat.lt_of_mul_lt_mul_left (a:=originDebtQ p (p*z))
  unfold originDebtCharge originBoard at hx
  convert hx using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_debt_ratio
#print axioms A211384Rounding.Peak.origin_debt_contest
