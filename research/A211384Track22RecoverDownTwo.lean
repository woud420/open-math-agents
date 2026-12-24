import A211384Track22RecoverDownSplit

/-!
# A bound for a piece containing only drops at powers and semiprimes
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTie.down_pure (h : FirstTie n z x y)
    {S T : Finset ℕ} (hp : 0 < p) (hu : 8838 ≤ u) (hv : v < n)
    (ht : v ≤ 3*u) (hl : u ≤ v) (hh : ∀ i ∈ T, u < i ∧ i ≤ v ∧ i ∈ S ∧ PurePower i) :
    4*(∑ i ∈ T, downFee S p u i) ≤ Q p u := by
  classical
  have hf (i) (hi : i ∈ T) : ∃ r, r.Prime ∧ ∃ k, i=r*r^k := by
    obtain ⟨r,k,hr,hd⟩ := (hh i hi).2.2.2
    exact ⟨r,hr,k,hd⟩
  choose! f hf' using hf
  have hm (i) (hi : i ∈ T) : f i ∈ Icc 2 v := by
    obtain ⟨hr,k,he⟩ := hf' i hi
    have hg := (hh i hi).2.1
    exact mem_Icc.mpr ⟨hr.two_le,(Nat.le_mul_of_pos_right (f i)
      (Nat.pow_pos (n:=k) hr.pos)).trans (by omega)⟩
  change 4 * (∑ i ∈ T, downFee S p u i) ≤ Q p u
  rw [←sum_fiberwise_of_maps_to hm]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [←Nat.mul_assoc,show 2*4=8 by decide]
  apply ledger_total (by omega)
  intro r hr _
  apply h.down_row hp hu hv ht hr
  intro i hi
  obtain ⟨hm',he⟩ := mem_filter.mp hi
  obtain ⟨ha,hb,hc,_⟩ := hh i hm'
  rw [←he]
  exact ⟨ha,hb,hc,hf' i hm'⟩

theorem FirstTie.down_two (h : FirstTie n z x y)
    (hp : 0 < p) (hu : 8838 ≤ u) (hv : v < n) (ht : v ≤ 3*u) (hl : u ≤ v)
    (hs : ∀ i ∈ otherFalls p u v, TwoPrimes i)
    (hb : ∀ i ∈ otherFalls p u v, 4*(otherFalls p u v).card*4 ≤ Q 2 (i/2)) :
    Q p u ≤ 2*Q p v := by
  classical
  let S := downSet p u v
  let T := otherFalls p u v
  have ha := down_cost (p:=p) (S:=S) hl (by simp [S])
  have he : downLevel S p u v = Q p v := by simp [downLevel,downScale,S]
  have hf : Ioc u v ∩ S = S := by
    apply inter_eq_right.mpr
    intro i hi
    have hh := downSet_mem.mp hi
    exact mem_Ioc.mpr ⟨hh.1,hh.2.1⟩
  rw [he,hf] at ha
  have hpw : 4*(∑ i ∈ S.filter PurePower, downFee S p u i) ≤ Q p u := by
    have hx := h.down_pure (S:=S) (T:=S.filter PurePower) hp hu hv ht hl (by
      intro i hi
      obtain ⟨ha',hh⟩ := mem_filter.mp hi
      obtain ⟨hx,hy,_⟩ := downSet_mem.mp ha'
      exact ⟨hx,hy,ha',hh⟩)
    exact hx
  have ht' : 4*(∑ i ∈ T, downFee S p u i) ≤ Q p u := by
    by_cases hn : T.Nonempty
    · have hc : 0 < T.card := card_pos.mpr hn
      have hh (i) (hi : i ∈ T) : (4*T.card)*downFee S p u i ≤ Q p u := by
        obtain ⟨ha',_⟩ := otherFalls_iff.mp hi
        obtain ⟨hx,hy,_⟩ := downSet_mem.mp ha'
        obtain ⟨r,s,hr,hq,_,heq⟩ := hs i hi
        have hg := h.prior.shift_semi (prime_iff.mpr hr) (prime_iff.mpr hq) heq.symm (by omega)
        have hm : 4*T.card*4 ≤ Q 2 (i/2) := hb i hi
        exact down_fee_cap hx (by omega) ha' hp (by omega)
          ((Nat.mul_le_mul_right _ (by omega : 4*T.card ≤ multiplier i)).trans_eq
            (multiplier_eq (by omega)))
      have hx := sum_le_card_nsmul T _ _ hh
      rw [←mul_sum,smul_eq_mul,Nat.mul_comm 4,Nat.mul_assoc] at hx
      exact Nat.le_of_mul_le_mul_left hx hc
    simp [not_nonempty_iff_eq_empty.mp hn]
  have hh : S.filter (fun i => ¬ PurePower i) = T := by
    ext i
    rw [mem_filter]
    exact otherFalls_iff.symm
  have hx := sum_filter_add_sum_filter_not S PurePower (downFee S p u)
  rw [hh] at hx
  have hx' : (∑ i ∈ S.filter PurePower, downFee S p u i) +
      (∑ i ∈ T, downFee S p u i) = ∑ i ∈ S, downFee S p u i := hx
  rw [←hx'] at ha
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.down_pure
#print axioms A211384Rounding.LastFall.FirstTie.down_two
