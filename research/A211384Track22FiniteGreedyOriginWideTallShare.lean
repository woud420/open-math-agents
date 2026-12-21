import A211384Track22FiniteGreedyOriginWideTallCount

/-!
# Common prime powers of incomparable tall divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

def OriginHeightCommon (n x z k q : Nat) :=
  ∃ T : Finset Nat,k<T.card ∧ (∀ d∈T,z≤d ∧ d<n ∧ d∣n ∧ ¬d∣x ∧ q∣multiplier d) ∧
    (∀ d∈T,∀ e∈T,d∣e → d=e)

def OriginHeightCeiling (n x z k c : Nat) :=
  ∀ t w,Nat.Prime t → 0<w → OriginHeightCommon n x z k (t^w) → t^w∣c


def originHeightFamily (n x z k : Nat) :=
  n.properDivisors.powerset.filter (fun T=>k<T.card ∧ (∀ d∈T,z≤d ∧ ¬d∣x) ∧ ∀ d∈T,∀ e∈T,d∣e → d=e)

def originHeightShare (n x z k : Nat) :=
  (originHeightFamily n x z k).lcm (fun T=>T.gcd multiplier)

theorem origin_height_members {T : Finset Nat} (_hn : 0<n) (h : T∈originHeightFamily n x z k) :
    OriginHeightCommon n x z k (T.gcd multiplier) := by
  obtain ⟨h₁,h₂,h₆,h₃⟩ := Finset.mem_filter.mp h
  refine ⟨T,h₂,?_,h₃⟩
  intro d hd
  obtain ⟨h₄,h₅⟩ := Nat.mem_properDivisors.mp (Finset.mem_powerset.mp h₁ hd)
  exact ⟨(h₆ _ hd).1,h₅,h₄,(h₆ _ hd).2,Finset.gcd_dvd hd⟩

theorem origin_height_share_pos (hn : 0<n) (x z k : Nat) :
    0<originHeightShare n x z k := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro T h
  obtain ⟨h₁,h₂,_⟩ := Finset.mem_filter.mp h
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (by omega : 0<T.card)
  have h₃ := (Nat.mem_properDivisors.mp (Finset.mem_powerset.mp h₁ hd)).1
  exact Finset.gcd_ne_zero_iff.mpr ⟨d,hd,(mul_pos_of_step (Nat.pos_of_dvd_of_pos h₃ hn)).ne'⟩

theorem origin_height_share_dvd (h : OriginHeightCommon n x z k q) : q∣originHeightShare n x z k := by
  obtain ⟨T,hT,hd,he⟩ := h
  have h₁ : T∈originHeightFamily n x z k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,hT,fun _ h=>⟨(hd _ h).1,(hd _ h).2.2.2.1⟩,he⟩
    intro d hv
    exact Nat.mem_properDivisors.mpr ⟨(hd _ hv).2.2.1,(hd _ hv).2.1⟩
  exact Nat.dvd_trans (Finset.dvd_gcd (f:=multiplier) (fun _ h=>(hd _ h).2.2.2.2))
    (Finset.dvd_lcm h₁)

theorem origin_height_share_ceiling (n x z k : Nat) :
    OriginHeightCeiling n x z k (originHeightShare n x z k) :=
  fun _ _ _ _ h=>origin_height_share_dvd h

end A211384Rounding
#print axioms A211384Rounding.origin_height_members
#print axioms A211384Rounding.origin_height_share_pos
#print axioms A211384Rounding.origin_height_share_dvd
#print axioms A211384Rounding.origin_height_share_ceiling
