import A211384Track22FiniteGreedyOriginWideOuterPressure

/-!
# All charges from multipliers occurring on at most two rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L : Finset Nat}

theorem origin_outer_sheet_few (hd : d∈originOuterSheet n x L) : OriginFew L d := by
  have hh := (Finset.mem_filter.mp hd).2
  intro r hr s hs t ht hd he hf
  by_contra! hn
  exact Nat.not_lt_of_ge hh (Finset.two_lt_card.mpr
    ⟨r,Finset.mem_filter.mpr ⟨hr,hd⟩,s,Finset.mem_filter.mpr ⟨hs,he⟩,
      t,Finset.mem_filter.mpr ⟨ht,hf⟩,hn⟩)

theorem OriginManyRows.sheet (o : OriginManyRows p z i L) (hr : r∈L) (x : Nat) :
    a r∣originOuterCost L z x r*
      (∏ d∈(originOuterSheet (p*p*z) x L).filter (fun d=>d∣r),multiplier d) := by
  obtain ⟨h₁,h₂,h₃⟩ := o.row _ hr
  apply origin_outer_cover h₁
  intro d hd hd'
  by_cases hx : d∣x
  · exact .inr (Nat.dvd_mul_left_of_dvd (divides (Nat.dvd_gcd hd' hx)) _)
  have h₄ : d∈(p*p*z).properDivisors \ x.divisors :=
    Finset.mem_sdiff.mpr ⟨Nat.mem_properDivisors.mpr ⟨Nat.dvd_trans hd' h₃,
      lt_of_le_of_lt (Nat.le_of_dvd h₁ hd') h₂⟩,fun h=>hx (Nat.mem_divisors.mp h).1⟩
  by_cases hv : OriginFew L d
  · exact .inl (Finset.mem_filter.mpr ⟨h₄,origin_many_few hv⟩)
  unfold OriginFew at hv
  push Not at hv
  obtain ⟨y,hy,w,hw,v,hv,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hv
  right
  apply Nat.dvd_mul_right_of_dvd
  by_cases h₁₁ : r=y
  · subst y
    exact o.charge hr hw hv h₈ h₉ h₁₀ hd' h₆ h₇
  by_cases h₁₂ : r=w
  · subst w
    exact o.charge hr hy hv h₈.symm h₁₀ h₉ hd' h₅ h₇
  exact o.charge hr hy hw h₁₁ h₁₂ h₈ hd' h₅ h₆

theorem origin_outer_sheet_pos (hn : 0<n) (hd : d∈originOuterSheet n x L) :
    0<multiplier d :=
  mul_pos_of_step (Nat.pos_of_dvd_of_pos
    (Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).1).1 hn)

end A211384Rounding
#print axioms A211384Rounding.origin_outer_sheet_few
#print axioms A211384Rounding.OriginManyRows.sheet
#print axioms A211384Rounding.origin_outer_sheet_pos
