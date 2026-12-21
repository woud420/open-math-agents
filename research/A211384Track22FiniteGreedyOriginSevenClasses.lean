import A211384Track22FiniteGreedyOriginSevenExceptions

/-!
# Classifying the exceptional gaps and endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_pack_break (hr : originPackSevenPrimes r) (hs : originPackSevenPrimes s)
    (hl : 7<r) (hh : r<s) (hb : s≤41) (he : 6*s<7*r) :
    (r=17 ∧ s=19) ∨ (r=29 ∧ s=31) ∨ (r=37 ∧ s=41) := by
  unfold originPackSevenPrimes at hr hs
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hr <;> omega

theorem origin_pack_back (hs : originPackSevenPrimes s) (ht : originPackSevenPrimes t)
    (hl : s<t) (hu : t<u) (ha : u≤47) :
    s≤41 ∧ t≤43 ∧ (u=23 → s≤17) ∧ (u=19 → s≤13) ∧ (u=29 → s≤19) ∧
      (u=31 → s≤23) ∧ (u=37 → s≤29) ∧ (u=41 → s≤31) ∧ (u=43 → s≤37) := by
  unfold originPackSevenPrimes at hs ht
  have hh : t≤43 := by omega
  have h₁ : s≤41 := by omega
  refine ⟨h₁,hh,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intro he;subst u;omega

theorem origin_pack_last_case (hr : originPackSevenPrimes r) (hs : originPackSevenPrimes s)
    (ht : originPackSevenPrimes t) (hu : originPackSevenPrimes u)
    (h₁ : 7<r) (h₂ : r<s) (h₃ : s<t) (h₄ : t<u) (ha : u≤49) :
    11≤r ∧ 13≤s ∧ 19≤u ∧ u≤47 ∧ t≤43 ∧ s≤41 ∧
      ((u=19 ∧ r=11 ∧ s=13 ∧ t=17) ∨
        (u=23 ∧ (r=11 ∨ r=13) ∧ s=17 ∧ t=19) ∨ OriginPackLast u s) := by
  have hi := origin_pack_ge11 hr h₁
  have hj := origin_pack_ge13 hs (by omega)
  have hk := origin_pack_ge17 ht (by omega)
  have hm := origin_pack_ge19 hu (by omega)
  have ho : u≤47 := by unfold originPackSevenPrimes at hu;omega
  obtain ⟨h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ := origin_pack_back hs ht h₃ h₄ ho
  refine ⟨hi,hj,hm,ho,h₆,h₅,?_⟩
  by_cases h : u=19
  · have hs₁ := h₈ h
    have ht₁ : t=17 := by unfold originPackSevenPrimes at ht;omega
    have hr₁ : r=11 := by unfold originPackSevenPrimes at hr;omega
    exact .inl ⟨h,hr₁,by omega,ht₁⟩
  right
  by_cases h' : u=23 ∧ 13<s
  · have hs₁ := h₇ h'.1
    have hs₂ := origin_pack_ge17 hs h'.2
    have ht₁ : t=19 := by unfold originPackSevenPrimes at ht;omega
    have hr₁ : r=11 ∨ r=13 := by unfold originPackSevenPrimes at hr;omega
    exact .inl ⟨h'.1,hr₁,by omega,ht₁⟩
  exact .inr ⟨by omega,by omega,h₉,h₁₀,h₁₁,h₁₂,h₁₃,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.origin_pack_break
#print axioms A211384Rounding.origin_pack_back
#print axioms A211384Rounding.origin_pack_last_case
