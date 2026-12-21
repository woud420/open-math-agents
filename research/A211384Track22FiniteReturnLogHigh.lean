import A211384Track22FiniteReturnLogBudget

/-!
# A fourth power excludes every odd tie with large least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open private flat_log_cost from A211384Track22FiniteSquareFlatCost

theorem Peak.return_ladder_strict (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hl : 4096≤z.minFac) : Q 2 z<Q 2 (z-1) := by
  apply Nat.lt_of_not_ge
  intro he
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<4)) hq
  have ho : ¬2∣z := by
    intro hh
    have := Nat.minFac_le_of_dvd (by decide : 2≤2) hh
    omega
  have ht := ((h.strict_or_half hz hb hs hf).1.resolve_left (Nat.not_lt_of_ge he)).1
  apply Nat.not_le_of_lt (h.pack_prime_cost hz hb hs hf he hr.le ho).2
  let s := z.minFac
  let x := z/s
  let m := (x.primeFactors.erase s).card
  let i := Nat.log 2 s
  let j := Nat.log 2 x
  have hs' : 4096≤s := hl
  have hi : 12≤ i := Nat.le_log_of_pow_le (by decide) hs'
  have h₁ : s*x=z := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have h₂ : i*m≤j := by
    refine Nat.le_trans (Nat.mul_le_mul_left _
      (Finset.card_le_card (Finset.erase_subset s x.primeFactors)))
      (flat_log_cost (by omega : 1<s) hx ?_)
    intro r hd
    obtain ⟨hp,hv,_⟩ := Nat.mem_primeFactors.mp hd
    apply Nat.minFac_le_of_dvd hp.two_le
    exact Nat.dvd_trans hv (by rw [←h₁];exact Nat.dvd_mul_left ..)
  obtain ⟨k,t,hw,hk,hc⟩ := return_ladder_split hi h₂
  have h₃ : z≤2^(t+12*k)*(s-1) := by
    have h₄ : x<2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [hw,show j+2=j+1+1 by omega,Nat.pow_succ,Nat.mul_assoc,←h₁,Nat.mul_comm s]
    exact Nat.mul_le_mul h₄.le (by omega)
  have h₄ : a (2^(12*k)*q) ≤ (Q 2 z^8*packCeiling z^5)^k*a q := by
    rcases hc with h₄|⟨v,hv,hd⟩
    · rw [h₄];simp
    exact h.return_ladder_cheap hz hb hs hf hr ho h₁ rfl hs' hv hd
  have h₅ := Nat.mul_le_mul_left (Q 2 z)
    (h.return_log_break_cost hz hb hs hf hr h₁ rfl ho h₃ h₄)
  rw [←Nat.mul_assoc,←Nat.pow_succ'] at h₅
  refine Nat.le_trans h₅ (h.return_log_both hz hq ht ?_)
  refine Nat.le_trans (return_ladder_budget hi (by omega : i*m+2≤t+12*k) hk) ?_
  rw [show i+t+12*k-2=i+j by omega,Nat.mul_comm 3,Nat.pow_mul,Nat.pow_add,←h₁]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega : s≠0))
    (Nat.pow_log_le_self 2 (by omega : x≠0))) _

end A211384Rounding
#print axioms A211384Rounding.Peak.return_ladder_strict
