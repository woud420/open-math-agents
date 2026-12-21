import A211384Track22FiniteReturnPitchCost

/-!
# A backward test using only the prefix through the lower row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

/-- Every proper divisor of 2i is at most i.  The pitch at 2i can be
computed using only the terms through i, even when i is not prime. -/
def returnPrefixPitch (f : Nat → Nat) (i : Nat) :=
  ((Finset.Icc 1 i).filter (fun d => d∣2*i)).lcm f / f i

theorem return_prefix_pitch {f : Nat → Nat} (hi : 0< i)
    (hh : ∀ d, 1≤d → d≤ i → f d=a d) :
    returnPrefixPitch f i=K 2 i := by
  unfold returnPrefixPitch K
  rw [hh i hi (Nat.le_refl _)]
  congr 1
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro d hd
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hd
    obtain ⟨hx,hy⟩ := Finset.mem_Icc.mp hu
    rw [hh _ hx hy]
    exact (part_spec _ _ _).mp (dvd_refl _) d hx (by omega) hv
  apply (part_spec _ _ _).mpr
  intro d h₁ h₂ h₃
  have hl : d≤ i := by
    obtain ⟨t,ht⟩ := h₃
    have ht' : 2≤t := by
      by_contra! h
      rcases (by omega : t=0 ∨ t=1) with rfl|rfl <;> simp at ht <;> omega
    have h₄ := Nat.mul_le_mul_left d ht'
    omega
  rw [←hh d h₁ hl]
  exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁,hl⟩,h₃⟩)

/-- Round the cap backwards through w consecutive positions ending at j.
The recursive argument at each step is the largest admissible upper bound
for the preceding position. -/
def returnPitchBack (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, k => k
  | w+1, j, k => returnPitchBack f w (j-1) (roundTo k (returnPrefixPitch f j))

theorem return_pitch_back {f : Nat → Nat} (hj : w+2≤j)
    (hf : ∀ d, 1≤d → d≤j → f d=a d)
    (hs : ∀ i, j-w≤ i → i<j → Q 2 i≤Q 2 (i+1))
    (hk : Q 2 j≤k) :
    Q 2 (j-w)≤returnPitchBack f w j k := by
  induction w generalizing j k with
  | zero => exact hk
  | succ w ih =>
    rw [returnPitchBack,show j-(w+1)=j-1-w by omega]
    have hu : Q 2 (j-1)≤Q 2 j := by
      simpa [Nat.sub_add_cancel (show 1≤j by omega)] using hs (j-1) (by omega) (by omega)
    apply ih (by omega) (fun d hd hl=>hf d hd (by omega)) (fun i hi hl=>hs i (by omega) (by omega))
    rw [return_prefix_pitch (by omega) hf]
    exact Nat.le_trans hu ((round_ge (pitch_dvd (by decide) (by omega))).mpr hk)

end A211384Rounding
#print axioms A211384Rounding.return_prefix_pitch
#print axioms A211384Rounding.return_pitch_back
