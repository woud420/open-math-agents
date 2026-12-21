import A211384Track22FiniteGreedyOriginWideDebtOutside

/-!
# Lcm over antichains restricted to the upper divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originOuterFamily (n x k : Nat) :=
  n.properDivisors.powerset.filter (fun T=>k<T.card ∧ (∀ d∈T,¬d∣x) ∧ ∀ d∈T,∀ e∈T,d∣e → d=e)

def originOuterShare (n x k : Nat) :=
  (originOuterFamily n x k).lcm (fun T=>T.gcd multiplier)

theorem origin_outer_members {T : Finset Nat} (hn : 0<n) (h : T∈originOuterFamily n x k) :
    OriginOuterCommon n x k (T.gcd multiplier) := by
  obtain ⟨h₁,h₂,h₆,h₃⟩ := Finset.mem_filter.mp h
  refine ⟨T,h₂,?_,h₃⟩
  intro d hd
  obtain ⟨h₄,h₅⟩ := Nat.mem_properDivisors.mp (Finset.mem_powerset.mp h₁ hd)
  exact ⟨Nat.pos_of_dvd_of_pos h₄ hn,h₅,h₄,h₆ _ hd,Finset.gcd_dvd hd⟩

theorem origin_outer_share_pos (hn : 0<n) (x k : Nat) :
    0<originOuterShare n x k := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro T h
  obtain ⟨h₁,h₂,_⟩ := Finset.mem_filter.mp h
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (by omega : 0<T.card)
  have h₃ := (Nat.mem_properDivisors.mp (Finset.mem_powerset.mp h₁ hd)).1
  exact Finset.gcd_ne_zero_iff.mpr ⟨d,hd,(mul_pos_of_step (Nat.pos_of_dvd_of_pos h₃ hn)).ne'⟩

theorem origin_outer_share_dvd (h : OriginOuterCommon n x k q) : q∣originOuterShare n x k := by
  obtain ⟨T,hT,hd,he⟩ := h
  have h₁ : T∈originOuterFamily n x k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hT,fun _ h=>(hd _ h).2.2.2.1,he⟩
    intro d hv
    exact Nat.mem_properDivisors.mpr ⟨(hd _ hv).2.2.1,(hd _ hv).2.1⟩
  exact Nat.dvd_trans (Finset.dvd_gcd (f:=multiplier) (fun _ h=>(hd _ h).2.2.2.2))
    (Finset.dvd_lcm h₁)

theorem origin_outer_share_ceiling (n x k : Nat) :
    OriginOuterCeiling n x k (originOuterShare n x k) :=
  fun _ _ _ _ h=>origin_outer_share_dvd h

end A211384Rounding
#print axioms A211384Rounding.origin_outer_members
#print axioms A211384Rounding.origin_outer_share_pos
#print axioms A211384Rounding.origin_outer_share_dvd
#print axioms A211384Rounding.origin_outer_share_ceiling
