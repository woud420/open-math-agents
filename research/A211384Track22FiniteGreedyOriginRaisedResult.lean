import A211384Track22FiniteGreedyOriginRaisedPrice

/-!
# At least two independent deletions or a pair of incomparable earlier multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginRaisedSet (p q z b d k : Nat) (l : Finset Nat) :=
  l⊆originCaps p z ∧ 2≤l.card ∧
    (∀ i∈l,originWeight z d k i*originDelta (originRaised p q) l i <
      originDelta (originLowD p z b) l i ∧
      ∀ t, IsPrime t → t∣originDelta (originLowD p z b) l i →
        ∃ u n,0<u ∧ u∣i ∧ (∀ j∈l,j≠i → ¬u∣j) ∧ 0<n ∧ b<t^n ∧
          t^n∣multiplier (p*u) ∧ t^n∣cofaceFree p z u) ∧
    (∀ i∈l,∀ j∈l,i≠j → Nat.Coprime (originDelta (originLowD p z b) l i)
      (originDelta (originLowD p z b) l j)) ∧
    ∀ e⊆l,e.Nonempty → (l \ e).Nonempty →
      d*Nat.gcd ((l \ e).lcm (originLowD p z b)) (e.lcm (originLowD p z b)) <
        Nat.gcd ((l \ e).lcm (originRaised p q)) (e.lcm (originRaised p q))

theorem Peak.origin_raised_set (h : Peak p q z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hd : 0<d) (hm : ¬OriginShift p q z b)
    (hw : d^(originCaps p z).card*z^k*originCombined p q z b≤d*slots p q z) :
    ∃ l,OriginRaisedSet p q z b d k l := by
  have hz' := Nat.zero_lt_of_lt h.base
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  unfold originCombined at hw
  rw [←Nat.mul_assoc] at hw
  obtain ⟨l,hl,hl',ht⟩ := h.origin_raised_family hz hn hs hf (Nat.lcmUpto_pos b)
    (Nat.pow_pos (Nat.lcmUpto_pos b)) hd (Nat.le_refl _) (fun _=>origin_global_cover h.pair.left hq hz' hm) hw
  have h₀ : l⊆primeRows z := Finset.Subset.trans hl (Finset.filter_subset ..)
  have hv := (origin_damped_all hp hz' h₀ (Nat.lcmUpto b)).1
  have hu := origin_raised_pos hp hq hz' h₀
  refine ⟨l,hl,hl',fun i hi=>⟨(ht.row hi hl' hv hu).1,
    fun _ ht=>origin_delta_witness h.pair.left hz' h₀ hi ht⟩,?_,
    fun _ he h₁ h₂=>ht.split he h₁ h₂ hv⟩
  intro i hi j hj hne
  have hh := origin_tag_pair hv hi hj hne (fun _=>1)
  have hx : ∀ i,originTag (originLowD p z b) (fun _=>1) l i=originDelta (originLowD p z b) l i := by
    intro i
    simp [originTag,originDelta,residual]
  rw [←hx i,←hx j]
  exact hh

theorem Peak.origin_raised_rate (h : Peak p q z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hb : 72≤jointBits z) (hq : q≤z)
    (hk : (2*z^k)^2≤a (z-1)) (hm : ¬OriginShift p q z (originRateCut z)) :
    ∃ l,OriginRaisedSet p q z (originRateCut z) (originRate z) k l := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hu := h.before.origin_combined_rate p hq' hq hz
    (Nat.le_mul_of_pos_left z (Nat.mul_pos hp hq')) h.base hb
  have he : 0<originRate z := Nat.two_pow_pos _
  apply h.origin_raised_set (by omega) hn hs hf he hm
  apply le_trans _ (Nat.le_mul_of_pos_left _ he)
  have hv := Nat.pow_le_pow_right he (Finset.card_filter_le (primeRows z) (fun i=>¬p∣z/i))
  have hx : 2*(originRate z^(originCaps p z).card*z^k*originCombined p q z (originRateCut z))≤a (z-1) := by
    apply le_trans _ (origin_product_le hk hu)
    change originRate z^(originCaps p z).card≤_ at hv
    convert Nat.mul_le_mul_left (2*z^k) (Nat.mul_le_mul_right
      (originCombined p q z (originRateCut z)) hv) using 1 <;> ac_rfl
  omega

theorem Peak.origin_raised_descent (h : Peak p q z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hb : 72≤jointBits z) (hq : q≤z)
    (hk : (2*z^k)^2≤a (z-1)) (hm : ¬OriginShift p q z (originRateCut z))
    (he : ∀ l,¬OriginRaisedSet p q z (originRateCut z) (originRate z) k l) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨l,hl⟩ := h.origin_raised_rate hz hn hs hf hh hb hq hk hm
  exact he l hl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_raised_descent
#print axioms A211384Rounding.Peak.origin_raised_rate
