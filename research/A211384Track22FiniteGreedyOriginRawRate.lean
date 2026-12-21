import A211384Track22FiniteGreedyOriginRawEstimate

/-!
# The raw pair budget is paid with no restriction on the number of distinct prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_raw_rate_multiply (hx : x^4≤n) (hy : y^16≤n) (hz : z^2≤n) :
    x*y^4*z≤n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul]
  have hv := Nat.pow_le_pow_left hz 2
  rw [←Nat.pow_mul] at hv
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hv)
    (by ring_nf;exact Nat.le_refl _)

theorem Peak.origin_raw_rate (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hb : 72≤jointBits z) (hp : p≤z)
    (hk : (2*z^k)^2≤a (z-1))
    (hm : originRawBill (p*p*z) (originRateCut z)^16≤a (z-1)) :
    ∃ l,OriginRawSet p z (originRateCut z) (originRate z) k l := by
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have hu := h.before.origin_raw_price hp hz
    (Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hp')) h.base hb
  have he : 0<originRate z := Nat.two_pow_pos _
  apply h.origin_raw_set (by omega) hn hs hf he
  have hx := origin_raw_rate_multiply hu hm hk
  have hv : 2*originRawCost p z (originRateCut z) (originRate z) k≤a (z-1) := by
    unfold originRawCost originRawTax originRawFee
    convert hx using 1;ring
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_raw_rate
