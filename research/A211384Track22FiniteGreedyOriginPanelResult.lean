import A211384Track22FiniteGreedyOriginPanelLabels

/-!
# Two or more incomparable earlier greedy jumps, with a quantitative bound on each cut
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def OriginPanelTrace (p q z b d k : Nat) (l : Finset Nat) :=
  l⊆primeRows z ∧ 2≤l.card ∧
  (∀ i∈l,originWeight z d k i*originDelta (originCrown p q) l i <
    originBundle p q z b l i ∧
      ∀ t,IsPrime t → t∣originBundle p q z b l i →
        ∃ u n,0<u ∧ OriginPlacement p q z l i u ∧ 0<n ∧ b<t^n ∧ t^n∣multiplier u) ∧
  (∀ i∈l,∀ j∈l,j≠i → ∀ u v,OriginPlacement p q z l i u → OriginPlacement p q z l j v → ¬u∣v) ∧
  (∀ t,IsPrime t → ∀ i∈l,∀ j∈l,∀ u∈l,t∣originBundle p q z b l i →
    t∣originBundle p q z b l j → t∣originBundle p q z b l u → i=j ∨ i=u ∨ j=u) ∧
    ∀ e⊆l,e.Nonempty → (l \ e).Nonempty →
      d*(originJoin (originLowD p z b) l e*originJoin (originLeafD q b) l e) <
        originJoin (originCrown p q) l e

theorem OriginPanelSet.trace (h : OriginPanelSet p q z b d k l)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) : OriginPanelTrace p q z b d k l := by
  obtain ⟨hl,hl',hh⟩ := h
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hd := (origin_damped_all hp' hz hl (Nat.lcmUpto b)).1
  have hy := origin_leaf_positive hq' hz hl b
  have hc := origin_crown_positive hp' hq' hz hl
  exact ⟨hl,hl',fun _ hi=>⟨hh.row hi hl' hd hy hc,
    fun _ ht=>origin_panel_charge hp hq' hz hl hi ht⟩,
    fun _ hi _ hj hne _ _ hu hv=>hu.off hv hp hq hz hl hi hj hne,
    fun _ ht _ hi _ hj _ hu=>origin_panel_two hp' hq' hz hl ht hi hj hu,
    fun _ he h₁ h₂=>hh.split he h₁ h₂ hc⟩

theorem Peak.origin_panel_descent (h : Peak p q z) (hz : 129≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p q z+1))
    (hb : 72≤jointBits z) (hq : q≤z) (hk : (2*z^k)^2≤a (z-1))
    (he : ∀ l,¬OriginPanelTrace p q z (originRateCut z) (originRate z) k l) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  obtain ⟨l,hl⟩ := h.origin_panel_rate hz hn hs hf hh hb hq hk
  exact he l (hl.trace h.pair.left h.pair.right (Nat.zero_lt_of_lt h.base))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_panel_descent
#print axioms A211384Rounding.OriginPanelSet.trace
