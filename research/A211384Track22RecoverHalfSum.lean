import A211384Track22RecoverHalfSplit

/-!
# Summing the remaining semiprimes through their half indices
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTie.lift_sum (h : FirstTie n z x y)
    {S : Finset ℕ} (hp : 0 < p) (hu : 8838 ≤ u) (hv : v < n)
    (hs : liftDown p u v ⊆ S)
    (hb : ∀ i ∈ liftDown p u v, 32*(liftDown p u v).card ≤ Q 2 (i/2)) :
    8*(∑ i ∈ liftDown p u v, downFee S p u i) ≤ Q p u := by
  let T := liftDown p u v
  change 8*(∑ i ∈ T, downFee S p u i) ≤ Q p u
  by_cases hn : T.Nonempty
  · have hc : 0 < T.card := card_pos.mpr hn
    have hh (i) (hi : i ∈ T) : (8*T.card)*downFee S p u i ≤ Q p u := by
      obtain ⟨ha,r,s,hr,hq,_,heq,_⟩ := liftDown_iff.mp hi
      obtain ⟨hx,hy,_⟩ := downSet_mem.mp (otherFalls_iff.mp ha).1
      have hg := h.prior.shift_semi (prime_iff.mpr hr) (prime_iff.mpr hq) heq.symm (by omega)
      have hm : 32*T.card ≤ Q 2 (i/2) := hb i hi
      exact down_fee_cap hx (by omega) (hs hi) hp (by omega)
        ((Nat.mul_le_mul_right _ (by omega : 8*T.card ≤ multiplier i)).trans_eq
          (multiplier_eq (by omega)))
    have hx := sum_le_card_nsmul T _ _ hh
    rw [←mul_sum,smul_eq_mul,Nat.mul_comm 8,Nat.mul_assoc] at hx
    exact Nat.le_of_mul_le_mul_left hx hc
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem FirstTie.small_piece (h : FirstTie n z x y)
    {S T : Finset ℕ} (hs : T ⊆ S) (hp : 0 < p) (hu : 8838*8838 ≤ u) (hv : v < n)
    (ht : v ≤ 3*u) (hl : u ≤ v)
    (hh : ∀ i ∈ T, u < i ∧ i ≤ v ∧ (PurePower i ∨ QuietProduct i)) :
    8*(∑ i ∈ T, downFee S p u i) ≤ 3*Q p u := by
  classical
  have ha := h.down_pure (S:=S) (T:=T.filter PurePower) hp (by omega : 8838 ≤ u) hv ht hl (by
    intro i hi
    obtain ⟨hi',hh'⟩ := mem_filter.mp hi
    obtain ⟨hx,hy,_⟩ := hh i hi'
    exact ⟨hx,hy,hs hi',hh'⟩)
  have hb := h.quiet_bound (S:=S) (T:=T.filter (fun i => ¬ PurePower i)) hp hu hv hl (by
    intro i hi
    obtain ⟨hi',hh'⟩ := mem_filter.mp hi
    obtain ⟨hx,hy,hj⟩ := hh i hi'
    exact ⟨hx,hy,hs hi',hj.resolve_left hh'⟩)
  have hsum : (∑ i ∈ T.filter PurePower, downFee S p u i) +
      (∑ i ∈ T.filter (fun i => ¬ PurePower i), downFee S p u i) = ∑ i ∈ T, downFee S p u i :=
    sum_filter_add_sum_filter_not T PurePower (downFee S p u)
  rw [←hsum]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.lift_sum
#print axioms A211384Rounding.LastFall.FirstTie.small_piece
