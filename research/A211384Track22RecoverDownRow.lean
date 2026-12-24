import A211384Track22RecoverDownBase

/-!
# Summing all powers of one prime after capping and rescaling
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTie.down_row (h : FirstTie n z x y)
    {S T : Finset ℕ} (hp : 0 < p) (hu : 8838 ≤ u) (hv : v < n)
    (ht : v ≤ 3*u) (hr : 2 ≤ r)
    (hh : ∀ i ∈ T, u < i ∧ i ≤ v ∧ i ∈ S ∧ r.Prime ∧ ∃ k, i=r*r^k) :
    8*r^2*(∑ i ∈ T, downFee S p u i) ≤ 2*Q p u := by
  have hc := power_count (S:=T) (x:=u) hr (by
    intro i hi
    obtain ⟨ha,hb,_,_,he⟩ := hh i hi
    exact ⟨ha,hb.trans ht,he⟩)
  rw [mul_sum]
  have hl (i) (hi : i ∈ T) : 8*r^2 * downFee S p u i ≤ Q p u := by
    obtain ⟨ha,hb,hs,hp',k,rfl⟩ := hh i hi
    apply down_fee_cap ha (by omega) hs hp (by positivity)
    rcases le_or_gt r 256 with h₁|h₁
    · exact h.down_power_small hp' (by omega) (by omega) h₁
    exact h.down_power_large hp' (by omega) (by omega) h₁
  have hv' := sum_le_card_nsmul T _ _ hl
  rw [smul_eq_mul] at hv'
  exact hv'.trans (Nat.mul_le_mul_right _ hc)

theorem FirstTie.down_total (h : FirstTie n z x y)
    {S : Finset ℕ} (hp : 0 < p) (hu : 8838 ≤ u) (hv : v < n)
    (ht : v ≤ 3*u) (hl : u ≤ v) (hh : ∀ i ∈ S, PurePower i) :
    4*(∑ i ∈ Ioc u v ∩ S, downFee S p u i) ≤ Q p u := by
  classical
  let T := Ioc u v ∩ S
  have hf (i) (hi : i ∈ T) : ∃ r, r.Prime ∧ ∃ k, i=r*r^k := by
    obtain ⟨r,k,hr,hd⟩ := hh i (mem_inter.mp hi).2
    exact ⟨r,hr,k,hd⟩
  choose! f hf' using hf
  have hm (i) (hi : i ∈ T) : f i ∈ Icc 2 v := by
    obtain ⟨hr,k,he⟩ := hf' i hi
    have hg := (mem_Ioc.mp (mem_inter.mp hi).1).2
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
  obtain ⟨ha,hb⟩ := mem_inter.mp hm'
  rw [←he]
  exact ⟨(mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2,hb,hf' i hm'⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.down_row
#print axioms A211384Rounding.LastFall.FirstTie.down_total
