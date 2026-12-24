import A211384Track22RecoverHalfRow

/-!
# A uniform charge for every product without an earlier quotient rise
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

def QuietProduct (i : ℕ) : Prop := ∃ s, s.Prime ∧
    ∃ r, 1 < r ∧ r < s ∧ i=r*s ∧ Q r s ≤ Q r (s-1)

theorem FirstTie.quiet_bound (h : FirstTie n z x y)
    {S T : Finset ℕ} (hp : 0 < p) (hu : 8838*8838 ≤ u) (hv : v < n)
    (hl : u ≤ v) (hh : ∀ i ∈ T, u < i ∧ i ≤ v ∧ i ∈ S ∧ QuietProduct i) :
    8*(∑ i ∈ T, downFee S p u i) ≤ Q p u := by
  classical
  have hf (i) (hi : i ∈ T) : QuietProduct i := (hh i hi).2.2.2
  unfold QuietProduct at hf
  choose! f hf' using hf
  have hm (i) (hi : i ∈ T) : f i ∈ Icc 2 v := by
    obtain ⟨hs,r,hr,_,he,_⟩ := hf' i hi
    have hg := (hh i hi).2.1
    have := lt_index hr hs.pos
    exact mem_Icc.mpr ⟨hs.two_le,by omega⟩
  rw [←sum_fiberwise_of_maps_to hm]
  apply ledger_total (by omega)
  intro s hs _
  apply h.half_row hp hu hv hs
  intro i hi
  obtain ⟨hm',he⟩ := mem_filter.mp hi
  obtain ⟨ha,hb,hc,_⟩ := hh i hm'
  rw [←he]
  exact ⟨ha,hb,hc,hf' i hm'⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.quiet_bound
