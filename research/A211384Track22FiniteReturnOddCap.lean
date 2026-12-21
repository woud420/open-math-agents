import A211384Track22FiniteReturnPitchBand

/-!
# Exact two-step feasibility through the intervening odd term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnOddMod (f : Nat → Nat) (j : Nat) :=
  ((Finset.Icc 1 j).filter (fun d => d∣2*j-1)).lcm f

theorem return_odd_mod {f : Nat → Nat} (hj : 2≤j)
    (hh : ∀ d, 1≤d → d≤j → f d=a d) :
    returnOddMod f j=modulus (2*j-1) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro d hd
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hd
    obtain ⟨hx,hy⟩ := Finset.mem_Icc.mp hu
    rw [hh _ hx hy]
    exact (part_spec _ _ _).mp (dvd_refl _) d hx (by omega) hv
  apply (part_spec _ _ _).mpr
  intro d h₁ h₂ h₃
  have hl : d≤j := by
    obtain ⟨t,ht⟩ := h₃
    have ht' : 2≤t := by
      by_contra! h
      rcases (by omega : t=0 ∨ t=1) with rfl|rfl <;> simp at ht <;> omega
    have h₄ := Nat.mul_le_mul_left d ht'
    omega
  rw [←hh d h₁ hl]
  exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,hl⟩,h₃⟩)

/-- The last admissible odd term and the resulting cap one step earlier. -/
def returnOddTop (f : Nat → Nat) (j k : Nat) :=
  roundTo (roundTo k (returnPrefixPitch f j)*f j-1) (returnOddMod f j)

def returnOddCap (f : Nat → Nat) (j k : Nat) :=
  min (roundTo k (returnPrefixPitch f j)) ((returnOddTop f j k-1)/f (j-1))

theorem return_odd_cap_iff {f : Nat → Nat} (hu : 0<u)
    (hh : 0<f (j-1)) :
    u≤returnOddCap f j k ↔
    ∃ v o, u≤v ∧ v≤k ∧ returnPrefixPitch f j∣v ∧ returnOddMod f j∣o ∧
      u*f (j-1)<o ∧ o<v*f j := by
  rw [returnOddCap,le_min_iff,Nat.le_div_iff_mul_le hh]
  have hp := Nat.mul_pos hu hh
  constructor
  · rintro ⟨hl,hr⟩
    have h₁ : u*f (j-1)<returnOddTop f j k := by omega
    have h₂ : returnOddTop f j k≤roundTo k (returnPrefixPitch f j)*f j-1 :=
      Nat.div_mul_le_self ..
    exact ⟨_,returnOddTop f j k,hl,Nat.div_mul_le_self ..,Nat.dvd_mul_left ..,
      Nat.dvd_mul_left ..,h₁,by omega⟩
  rintro ⟨v,o,h₁,h₂,h₃,h₄,h₅,h₆⟩
  have h₇ := (round_ge h₃).mpr h₂
  have h₈ := Nat.mul_le_mul_right (f j) h₇
  have h₉ : o≤returnOddTop f j k := (round_ge h₄).mpr (by omega)
  exact ⟨Nat.le_trans h₁ h₇, by omega⟩

end A211384Rounding
#print axioms A211384Rounding.return_odd_mod
#print axioms A211384Rounding.return_odd_cap_iff
