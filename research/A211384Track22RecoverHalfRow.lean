import A211384Track22RecoverHalfCap

/-!
# Counting all products with a fixed larger prime
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTie.half_row (h : FirstTie n z x y)
    {S T : Finset ℕ} (hp : 0 < p) (hu : 8838*8838 ≤ u) (hv : v < n)
    (hs : 2 ≤ s) (hh : ∀ i ∈ T, u < i ∧ i ≤ v ∧ i ∈ S ∧ s.Prime ∧
      ∃ r, 1 < r ∧ r < s ∧ i=r*s ∧ Q r s ≤ Q r (s-1)) :
    8*s^2*(∑ i ∈ T, downFee S p u i) ≤ Q p u := by
  have hsub : T ⊆ (range s).image (fun r => r*s) := by
    intro i hi
    obtain ⟨_,_,_,_,r,_,hl,rfl,_⟩ := hh i hi
    exact mem_image.mpr ⟨r,mem_range.mpr hl,rfl⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_range] at hc
  have hb (i) (hi : i ∈ T) : 8*s^2*s*downFee S p u i ≤ Q p u := by
    obtain ⟨ha,hb,hm,hp',r,hr,hl,rfl,hq⟩ := hh i hi
    have ht : 8838 ≤ s := by
      by_contra! ht
      have := Nat.mul_le_mul (by omega : r ≤ 8838) ht.le
      omega
    have hi' := lt_index hr hp'.pos
    apply jump_fee_cap ha (by omega) hm hp (by positivity)
    exact (Nat.mul_le_mul_right _ (h.extra_cube ht (by omega))).trans
      (half_lift hr hp' (by omega) hq)
  have hx := sum_le_card_nsmul T _ _ hb
  rw [←mul_sum,smul_eq_mul,Nat.mul_comm _ s,Nat.mul_assoc] at hx
  exact Nat.le_of_mul_le_mul_left (hx.trans (Nat.mul_le_mul_right _ hc)) (by omega)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.half_row
