import A211384Track22FiniteGreedyOriginReverseEstimate

/-!
# A shared earlier reverse jump on every deletion or at least thirty-three incomparable private jumps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

set_option exponentiation.threshold 512 in
theorem origin_reverse_multiply (hx : x^4≤n) (hy : y^264≤n) (hz : z^2≤n) :
    x*y^66*z≤n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul]
  have hv := Nat.pow_le_pow_left hz 2
  rw [←Nat.pow_mul] at hv
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hv)
    (by ring_nf;exact Nat.le_refl _)

theorem Peak.origin_reverse_rate (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (hb : 72≤jointBits z) (hp : p≤z)
    (hk : (2*z^k)^2≤a (z-1))
    (hm : originRawBill (p*p*z) (originSmallCut z)^264≤a (z-1)) :
    OriginReverseOr p z (originSmallCut z) (originRate z) k 32 := by
  have hp' := Nat.zero_lt_of_lt h.pair.left.large
  have hu := h.before.origin_reverse_price hp hz
    (Nat.le_mul_of_pos_left z (Nat.mul_pos hp' hp')) h.base hb
  have he : 0<originRate z := Nat.two_pow_pos _
  apply h.origin_reverse_or (by omega) hn hs hf he (by decide)
  have hx := origin_reverse_multiply hu hm hk
  have hv : 2*originReverseCost p z (originSmallCut z) (originRate z) k 32≤a (z-1) := by
    unfold originReverseCost originRawTax originRawFee
    convert hx using 1;ring
  omega

theorem Peak.origin_reverse_descent (h : Peak p p z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hb : 72≤jointBits z) (hp : p≤z) (hk : (2*z^k)^2≤a (z-1))
    (hm : originRawBill (p*p*z) (originSmallCut z)^264≤a (z-1))
    (he : ∀ l,¬OriginReverse p z (originSmallCut z) (originRate z) k l)
    (hv : ∀ l : Finset Nat,32<l.card → ¬OriginRawTrace p z (originSmallCut z) (originRate z) k l) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  rcases h.origin_reverse_rate hz hn hs hf hh hb hp hk hm with ⟨l,hl⟩|⟨l,h₁,h₂⟩
  · exact he l hl
  exact hv l h₁ h₂

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_reverse_descent
