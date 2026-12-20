import A211384Track22FiniteGreedyOriginDampedNetwork

/-!
# A single logarithmic allowance yields independent multipliers and opposite gains at once
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_network (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hw : d^(primeRows z).card*z^k*Nat.lcmUpto b^(z.log2+1)≤slots p q z) :
    ∃ l,OriginNetwork p q z b d k l := by
  obtain ⟨l,hl,ht⟩ := h.origin_damped_bloc hz hs hf (by decide : 0<1)
    (Nat.lcmUpto_pos b) (by rw [Nat.one_mul];exact hw)
  have hh := (origin_upper_damped_all (B:=Nat.lcmUpto b) h.pair.left.large
    (Nat.zero_lt_of_lt h.pair.right.large) (Nat.zero_lt_of_lt h.base) hl).2
  have hu := Nat.le_of_dvd (face_new_pos h.pair.left.large
    (Nat.zero_lt_of_lt h.pair.right.large) (Nat.zero_lt_of_lt h.base) hl) hh
  obtain ⟨m,hm,he⟩ := origin_bloc_min (f:=l) ht.1
    (show OriginBloc (originLowD p z b) (originHighD p q z b) (originWeight z d k) 1 l from
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hu) ht.2.1)
  exact ⟨m,origin_damped_network h.pair.left h.pair.right (by omega)
    (Finset.Subset.trans hm hl) he⟩

theorem Peak.origin_network_rate (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hb : 72≤jointBits z)
    (hk : (2*z^k)^2≤a (z-1)) :
    ∃ l,OriginNetwork p q z (originRateCut z) (originRate z) k l := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hu := h.before.origin_rate_cost (Nat.le_mul_of_pos_left z (Nat.mul_pos hp hq)) h.base hb
  have hv : z.log2+1≤2*z.log2-1 := by
    have ht := Nat.lt_log2_self (n:=z)
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : z.log2+1≤2)
    omega
  apply h.origin_network hz hs hf
  have hm := Nat.mul_le_mul_left (originRate z^(primeRows z).card)
    (Nat.pow_le_pow_right (Nat.lcmUpto_pos (originRateCut z)) hv)
  have hx : 2*(originRate z^(primeRows z).card*z^k*Nat.lcmUpto (originRateCut z)^(z.log2+1))≤a (z-1) := by
    unfold originCutoff at hu
    apply le_trans _ (origin_product_le hk hu)
    convert Nat.mul_le_mul_left (2*z^k) hm using 1 <;> ac_rfl
  omega

theorem Peak.origin_network_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p q z+1))
    (hb : 72≤jointBits z) (hk : (2*z^k)^2≤a (z-1))
    (hn : ∀ l,¬OriginNetwork p q z (originRateCut z) (originRate z) k l) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨l,hl⟩ := h.origin_network_rate hz hs hf hh hb hk
  exact hn l hl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_network_descent
#print axioms A211384Rounding.Peak.origin_network
