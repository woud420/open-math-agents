import A211384Track22FiniteGreedyOriginSurgeRoute

/-!
# Either independent private losses or a large product of earlier incomparable charges and rises
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginCoalNet (p q z b d k : Nat) (l : Finset Nat) :=
  l⊆originCaps p z ∧ 2≤l.card ∧
    (∀ i∈l,originWeight z d k i*originDelta (originCoal p q z) l i <
      originDelta (originLowD p z b) l i ∧
      ∀ t, IsPrime t → t∣originDelta (originLowD p z b) l i →
        ∃ u n,0<u ∧ u∣i ∧ (∀ j∈l,j≠i → ¬u∣j) ∧ 0<n ∧ b<t^n ∧
          t^n∣multiplier (p*u) ∧ t^n∣cofaceFree p z u) ∧
    (∀ i∈l,∀ j∈l,i≠j → Nat.Coprime (originDelta (originLowD p z b) l i)
      (originDelta (originLowD p z b) l j)) ∧
    ∀ e⊆l,e.Nonempty → (l \ e).Nonempty →
      d*Nat.gcd ((l \ e).lcm (originLowD p z b)) (e.lcm (originLowD p z b)) <
        Nat.gcd ((l \ e).lcm (originCoal p q z)) (e.lcm (originCoal p q z))

theorem OriginCoalSet.net (ht : OriginCoalSet p q z b d k l)
    (hp' : IsPrime p) (hq : 0<q) (hz' : 0<z) : OriginCoalNet p q z b d k l := by
  obtain ⟨hl,hl',ht⟩ := ht
  have hp := Nat.zero_lt_of_lt hp'.large
  have h₀ : l⊆primeRows z := Finset.Subset.trans hl (Finset.filter_subset ..)
  have hv := (origin_damped_all hp hz' h₀ (Nat.lcmUpto b)).1
  have hu := origin_coal_positive hp hq hz' h₀
  refine ⟨hl,hl',fun i hi=>⟨(ht.row hi hl' hv hu).1,
    fun _ ht=>origin_delta_witness hp' hz' h₀ hi ht⟩,?_,
    fun _ he h₁ h₂=>ht.split he h₁ h₂ hv⟩
  intro i hi j hj hne
  have hh := origin_tag_pair hv hi hj hne (fun _=>1)
  have hx : ∀ i,originTag (originLowD p z b) (fun _=>1) l i=originDelta (originLowD p z b) l i := by
    intro i
    simp [originTag,originDelta,residual]
  rw [←hx i,←hx j]
  exact hh


def OriginExcess (p q z b : Nat) :=
  a (z-1)^3<originSurplus p q z b^8 ∧
  ∀ t n,IsPrime t → 0<n → t^n∣originSurplus p q z b →
    ∃ i∈originCaps p z,OriginSurgePair p q (z/i) i b t n

theorem Peak.origin_surge_cases (h : Peak p q z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (hb : 72≤jointBits z) (hq : q≤z)
    (hk : (2*z^k)^2≤a (z-1)) :
    (∃ l,OriginCoalNet p q z (originRateCut z) (originRate z) k l) ∨
      OriginExcess p q z (originRateCut z) := by
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hz' := Nat.zero_lt_of_lt h.base
  by_cases hm : originSurplus p q z (originRateCut z)^8≤a (z-1)^3
  · obtain ⟨l,hl⟩ := h.origin_coal_rate hz hn hs hf hh hb hq hk hm
    exact .inl ⟨l,hl.net h.pair.left hq' hz'⟩
  obtain ⟨_,_,he⟩ := h.step_resets (by omega) (by omega) hs hf
  exact .inr ⟨Nat.lt_of_not_ge hm,fun _ _=>origin_surplus_routes h.pair.left hq' hz' he⟩

theorem Peak.origin_surge_descent (h : Peak p q z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p q z+1))
    (hb : 72≤jointBits z) (hq : q≤z) (hk : (2*z^k)^2≤a (z-1))
    (hm : ¬OriginExcess p q z (originRateCut z))
    (he : ∀ l,¬OriginCoalNet p q z (originRateCut z) (originRate z) k l) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨l,hl⟩ := (h.origin_surge_cases hz hn hs hf hh hb hq hk).resolve_right hm
  exact he l hl

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_surge_descent
#print axioms A211384Rounding.Peak.origin_surge_cases
