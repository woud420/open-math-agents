import A211384Track22FiniteReturnLogMixedTable

/-!
# Projection eliminates ties with a least prime of 37
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_mix_terms (hz : 1140≤z) (hs : s=z.minFac) (he : s*x=z)
    (hu : 37≤s ∧ s<64 ∨ 79≤s ∧ s<128 ∨ 223≤s ∧ s<256) :
    ∃ t, z-1≤2^t*(s-1) ∧
      4*2^(x.primeFactors.erase s).card*3^(Nat.log 2 s*(x.primeFactors.erase s).card+t)≤z^3 := by
  let S := x.primeFactors.erase s
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have hd : (∏ r∈S, r)∣x := Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.erase_subset s x.primeFactors)) (Nat.prod_primeFactors_dvd _)
  have hp := Nat.mul_le_mul_left s (Nat.le_of_dvd hx hd)
  rw [he] at hp
  have hr (r : Nat) (hr : r∈S) : Nat.Prime r ∧ s<r := by
    obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hr
    obtain ⟨hr',hd,_⟩ := Nat.mem_primeFactors.mp hw
    refine ⟨hr',Nat.lt_of_le_of_ne ?_ (Ne.symm hne)⟩
    rw [hs]
    apply Nat.minFac_le_of_dvd hr'.two_le
    exact Nat.dvd_trans hd (by rw [←he];exact Nat.dvd_mul_left ..)
  apply return_log_mix_round (by omega) (by omega)
  have aux {w k t : Nat} {T : Finset Nat} (h : returnMixTable w k t T)
      (hw : w≤s) (hk : s<2^(k+1)) :
      4^5*2^8*(2^5*3^(5*Nat.log 2 s))^S.card≤(s-1)^8*z^7 := by
    have hh := h.budget (S:=S) (fun r ha=>⟨(hr r ha).1,Nat.lt_of_le_of_lt hw (hr r ha).2⟩)
    have hi := Nat.log_lt_of_lt_pow (by omega : s≠0) hk
    have hi' := Nat.le_of_lt_succ hi
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3)
      (Nat.mul_le_mul_left _ hi'))) _)) (Nat.le_trans hh (Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega) _) ?_))
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_trans (Nat.mul_le_mul_right _ hw) hp) _
  obtain ⟨h₁,h₂,h₃⟩ := return_mix_table
  rcases hu with hu|hu|hu
  · exact aux h₁ hu.1 hu.2
  · exact aux h₂ hu.1 hu.2
  · exact aux h₃ hu.1 hu.2

theorem Peak.return_mix_strict (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hu : 37≤z.minFac ∧ z.minFac<64 ∨ 79≤z.minFac ∧ z.minFac<128 ∨
      223≤z.minFac ∧ z.minFac<256) : Q 2 z<Q 2 (z-1) := by
  apply Nat.lt_of_not_ge
  intro he
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<4)) hq
  have ho : ¬2∣z := by
    intro hh
    have := Nat.minFac_le_of_dvd (by decide : 2≤2) hh
    omega
  have hx := ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).1
  obtain ⟨t,ht,hm⟩ := return_mix_terms (return_initial hz (h.step_strict (by omega) hb hs hf))
    rfl (Nat.mul_div_cancel' (Nat.minFac_dvd _)) hu
  have hh := h.return_log_mix_cost hz hb hs hf hr
    (Nat.mul_div_cancel' (Nat.minFac_dvd _)) rfl ho ht
  have hy := Nat.mul_le_mul_left (Q 2 z) hh
  rw [←Nat.mul_assoc,←Nat.pow_succ'] at hy
  exact Nat.not_le_of_lt (h.pack_prime_cost hz hb hs hf he hr.le ho).2
    (Nat.le_trans hy (h.return_log_both hz hq hx hm))

theorem Peak.return_tie_small (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^4≤q)
    (hu : z.minFac≤63 ∨ 79≤z.minFac ∧ z.minFac<128 ∨ 223≤z.minFac ∧ z.minFac<256) :
    2∣z ∧ 0<tieGap q z ∧ Q 2 z*tieGap q z≤Q 2 q ∧
      2*tieGap q z*a (z-1)<a z := by
  by_cases hl : z.minFac<37
  · exact h.return_tie_fourth hz hb hs hf he hq (by omega) (by omega)
  exact False.elim (Nat.not_le_of_lt (h.return_mix_strict hz hb hs hf hq (by omega)) he)

end A211384Rounding
#print axioms A211384Rounding.return_mix_terms
#print axioms A211384Rounding.Peak.return_mix_strict
#print axioms A211384Rounding.Peak.return_tie_small
