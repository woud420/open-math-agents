import A211384Track22FiniteGreedyOriginSurgePrice

/-!
# The first alternative gives a weighted family of at least two private deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginCoalSet (p q z b d k : Nat) (l : Finset Nat) :=
  l⊆originCaps p z ∧ 2≤l.card ∧
    OriginLeast (originLowD p z b) (originCoal p q z) (originWeight z d k) d l

theorem Peak.origin_coal_rate (h : Peak p q z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hb : 72≤jointBits z) (hq : q≤z)
    (hk : (2*z^k)^2≤a (z-1)) (hm : originSurplus p q z (originRateCut z)^8≤a (z-1)^3) :
    ∃ l,OriginCoalSet p q z (originRateCut z) (originRate z) k l := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  have hu := h.before.origin_surge_rate p hq' hq hz
    (Nat.le_mul_of_pos_left z (Nat.mul_pos hp hq')) h.base hb
  have he : 0<originRate z := Nat.two_pow_pos _
  have hv := Nat.pow_le_pow_right he (Finset.card_filter_le (primeRows z) (fun i=>¬p∣z/i))
  let b := originRateCut z
  let c := (originCaps p z).lcm (originSurge p q z)
  have hc : 0<c := by
    apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    exact fun _ hi=>(origin_surge_pos hp hq' ((origin_caps_iff hz').mp hi).1.1.1).ne'
  apply h.origin_coal_family (by omega) hn hs hf (Nat.lcmUpto_pos b) hc he (Nat.le_refl _)
    (fun _ hi=>Finset.dvd_lcm hi)
  apply le_trans _ (Nat.le_mul_of_pos_left _ he)
  have hd : c ≤ originSurplus p q z b * originGlobal p q z b :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..) hc)
      (Nat.pow_pos (Nat.lcmUpto_pos _))) ((residual_spec hc).mp (Nat.dvd_refl _))
  have hx : 2*(originRate z^(originCaps p z).card*z^k*Nat.lcmUpto b^(z.log2+1)*c)≤a (z-1) := by
    apply le_trans _ (origin_surge_product hu hm hk)
    change originRate z^(originCaps p z).card≤_ at hv
    unfold originCombined
    change _≤originRate z^(primeRows z).card*(Nat.lcmUpto b^(z.log2+1)*originGlobal p q z b)*
      originSurplus p q z b*(2*z^k)
    convert Nat.mul_le_mul_left (2*z^k*Nat.lcmUpto b^(z.log2+1)) (Nat.mul_le_mul hv hd)
      using 1 <;> ring
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_coal_rate
