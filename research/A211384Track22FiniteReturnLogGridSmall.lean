import A211384Track22FiniteReturnLogGrid

/-!
# Paying a separate denominator with each projected column
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_grid_wallet (h : Peak 2 q z) (hz : 26≤z)
    (hd : 1<d) (hl : d≤z) (hq : z^4≤q)
    (ht : Q 2 d*Q z q≤Q 2 d*(Q 2 z^m*packCeiling z^t)) (hm : 4*2^m*3^t≤z^3) :
    Q 2 d*Q z q≤a q := by
  obtain ⟨i,hi,hu,h₁,h₂⟩ : ∃ i, 1< i ∧ i≤z ∧ Q 2 d≤Q 2 i ∧ Q 2 z≤Q 2 i := by
    rcases Nat.le_total (Q 2 d) (Q 2 z) with hh|hh
    · exact ⟨z,by omega,le_rfl,hh,le_rfl⟩
    exact ⟨d,hd,hl,le_rfl,hh⟩
  apply Nat.le_trans ht
  apply Nat.le_trans _ (h.return_log_grid hz hi hu hq hm)
  rw [←Nat.mul_assoc,Nat.pow_succ']
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₂ _))

theorem Peak.return_mix_strict_grid (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hd : 1<d) (hd' : d≤z) (hu : 37≤z.minFac ∧ z.minFac<64 ∨ 79≤z.minFac ∧ z.minFac<128 ∨
      223≤z.minFac ∧ z.minFac<256) :
    Q 2 d*Q z q≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<4)) hq
  have ho : ¬2∣z := by
    intro hh
    have := Nat.minFac_le_of_dvd (by decide : 2≤2) hh
    omega
  obtain ⟨t,ht,hm⟩ := return_mix_terms (return_initial hz (h.step_strict (by omega) hb hs hf))
    rfl (Nat.mul_div_cancel' (Nat.minFac_dvd _)) hu
  have hh := h.return_log_mix_cost hz hb hs hf hr
    (Nat.mul_div_cancel' (Nat.minFac_dvd _)) rfl ho ht
  have hy := Nat.mul_le_mul_left (Q 2 d) hh
  exact h.return_grid_wallet hz hd hd' hq (hy) (by
    exact hm)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_grid_wallet
#print axioms A211384Rounding.Peak.return_mix_strict_grid
