import A211384Track22RecoverJumpPowers

/-!
# An eighth for actual jumps at products without a rise
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTie.jump_half (h : FirstTie n z x y)
    {T : Finset ℕ} (p : ℕ) (hu : 8838*8838 ≤ u) (hv : v < n)
    (hs : 2 ≤ s) (hh : ∀ i ∈ T, u < i ∧ i ≤ v ∧ s.Prime ∧
      ∃ r, 1 < r ∧ r < s ∧ i=r*s ∧ Q r s ≤ Q r (s-1)) :
    8*s^2*(∑ i ∈ T, badJump p i) ≤ a v := by
  have hsub : T ⊆ (range s).image (fun r => r*s) := by
    intro i hi
    obtain ⟨_,_,_,r,_,hl,rfl,_⟩ := hh i hi
    exact mem_image.mpr ⟨r,mem_range.mpr hl,rfl⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_range] at hc
  have hb (i) (hi : i ∈ T) : 8*s^2*s*badJump p i ≤ a v := by
    obtain ⟨ha,hb,hp',r,hr,hl,rfl,hq⟩ := hh i hi
    have ht : 8838 ≤ s := by
      by_contra! ht
      have := Nat.mul_le_mul (by omega : r ≤ 8838) ht.le
      omega
    have hi' := lt_index hr hp'.pos
    apply le_trans _ (term_mono hb)
    have hm : badJump p (r*s) ≤ a (r*s)-a (r*s-1) := by unfold badJump;split <;> omega
    apply (Nat.mul_le_mul_left _ hm).trans
    exact (Nat.mul_le_mul_right _ (h.extra_cube ht (by omega))).trans
      (half_lift hr hp' (by omega) hq)
  have hx := sum_le_card_nsmul T _ _ hb
  rw [←mul_sum,smul_eq_mul,Nat.mul_comm _ s,Nat.mul_assoc] at hx
  exact Nat.le_of_mul_le_mul_left (hx.trans (Nat.mul_le_mul_right _ hc)) (by omega)

theorem FirstTie.jump_quiet (h : FirstTie n z x y)
    {T : Finset ℕ} (p : ℕ) (hu : 8838*8838 ≤ u) (hv : v < n)
    (hl : u ≤ v) (hh : ∀ i ∈ T, u < i ∧ i ≤ v ∧ QuietProduct i) :
    8*(∑ i ∈ T, badJump p i) ≤ a v := by
  classical
  have hf (i) (hi : i ∈ T) : QuietProduct i := (hh i hi).2.2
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
  apply h.jump_half p hu hv hs
  intro i hi
  obtain ⟨hm',he⟩ := mem_filter.mp hi
  obtain ⟨ha,hb,_⟩ := hh i hm'
  rw [←he]
  exact ⟨ha,hb,hf' i hm'⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.jump_half
#print axioms A211384Rounding.LastFall.FirstTie.jump_quiet
