import A211384Track22RecoverJumpForce

/-!
# Prime powers use at most a quarter of the final term in actual jumps
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem FirstTie.jump_row (h : FirstTie n z x y)
    {T : Finset ℕ} (p : ℕ) (hu : 8838 ≤ u) (hv : v < n)
    (ht : v ≤ 3*u) (hr : 2 ≤ r)
    (hh : ∀ i ∈ T, u < i ∧ i ≤ v ∧ r.Prime ∧ ∃ k, i=r*r^k) :
    8*r^2*(∑ i ∈ T, badJump p i) ≤ 2*a v := by
  have hc := power_count (S:=T) (x:=u) hr (by
    intro i hi
    obtain ⟨ha,hb,_,he⟩ := hh i hi
    exact ⟨ha,hb.trans ht,he⟩)
  rw [mul_sum]
  have hl (i) (hi : i ∈ T) : 8*r^2 * badJump p i ≤ a v := by
    obtain ⟨ha,hb,hp',k,rfl⟩ := hh i hi
    have hh' : badJump p (r*r^k) ≤ modulus (r*r^k) := by
      have := step_le (by omega : 3 ≤ r*r^k)
      unfold badJump
      split <;> omega
    apply (Nat.mul_le_mul_left _ hh').trans
    apply le_trans _ (term_mono hb)
    rcases le_or_gt r 256 with h₁|h₁
    · exact h.down_power_small hp' (by omega) (by omega) h₁
    exact h.down_power_large hp' (by omega) (by omega) h₁
  have hv' := sum_le_card_nsmul T _ _ hl
  rw [smul_eq_mul] at hv'
  exact hv'.trans (Nat.mul_le_mul_right _ hc)


theorem FirstTie.jump_pure (h : FirstTie n z x y)
    {T : Finset ℕ} (p : ℕ) (hu : 8838 ≤ u) (hv : v < n)
    (ht : v ≤ 3*u) (hl : u ≤ v) (hh : ∀ i ∈ T, u < i ∧ i ≤ v ∧ PurePower i) :
    4*(∑ i ∈ T, badJump p i) ≤ a v := by
  classical
  have hf (i) (hi : i ∈ T) : ∃ r, r.Prime ∧ ∃ k, i=r*r^k := by
    obtain ⟨r,k,hr,hd⟩ := (hh i hi).2.2
    exact ⟨r,hr,k,hd⟩
  choose! f hf' using hf
  have hm (i) (hi : i ∈ T) : f i ∈ Icc 2 v := by
    obtain ⟨hr,k,he⟩ := hf' i hi
    have hg := (hh i hi).2.1
    exact mem_Icc.mpr ⟨hr.two_le,(Nat.le_mul_of_pos_right (f i)
      (Nat.pow_pos (n:=k) hr.pos)).trans (by omega)⟩
  change 4 * (∑ i ∈ T, badJump p i) ≤ a v
  rw [←sum_fiberwise_of_maps_to hm]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [←Nat.mul_assoc,show 2*4=8 by decide]
  apply ledger_total (by omega)
  intro r hr _
  apply h.jump_row p hu hv ht hr
  intro i hi
  obtain ⟨hm',he⟩ := mem_filter.mp hi
  obtain ⟨ha,hb,_⟩ := hh i hm'
  rw [←he]
  exact ⟨ha,hb,hf' i hm'⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTie.jump_row
#print axioms A211384Rounding.LastFall.FirstTie.jump_pure
