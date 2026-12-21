import A211384Track22FiniteReturnLogGridSmall

/-!
# The fourth power cost holds without any tie hypothesis
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open private flat_log_cost from A211384Track22FiniteSquareFlatCost

theorem Peak.return_ladder_strict_grid (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hd : 1<d) (hd' : d≤z) (hl : 4096≤z.minFac) :
    Q 2 d*Q z q≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<4)) hq
  have ho : ¬2∣z := by
    intro hh
    have := Nat.minFac_le_of_dvd (by decide : 2≤2) hh
    omega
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
  have h₅ := Nat.mul_le_mul_left (Q 2 d)
    (h.return_log_break_cost hz hb hs hf hr h₁ rfl ho h₃ h₄)
  exact h.return_grid_wallet hz hd hd' hq (h₅) (by
    refine Nat.le_trans (return_ladder_budget hi (by omega : i*m+2≤t+12*k) hk) ?_
    rw [show i+t+12*k-2=i+j by omega,Nat.mul_comm 3,Nat.pow_mul,Nat.pow_add,←h₁]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega : s≠0))
      (Nat.pow_log_le_self 2 (by omega : x≠0))) _)

theorem Peak.return_rung_strict_grid (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hd : 1<d) (hd' : d≤z) (hl : 64≤z.minFac) (hu : z.minFac<4096) :
    Q 2 d*Q z q≤a q := by
  have hr : z<q := Nat.lt_of_lt_of_le
    (by simpa using Nat.pow_lt_pow_right (by omega : 1<z) (by decide : 1<4)) hq
  have ho : ¬2∣z := by
    intro hh
    have := Nat.minFac_le_of_dvd (by decide : 2≤2) hh
    omega
  let s := z.minFac
  let x := z/s
  let m := (x.primeFactors.erase s).card
  let i := Nat.log 2 s
  have hs' : 64≤s := hl
  have hi : 6≤ i := Nat.le_log_of_pow_le (by decide) hs'
  have h₁ : s*x=z := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  obtain ⟨S,hm,hp,hh⟩ := return_log_factor_set hz rfl h₁ (show m=(x.primeFactors.erase s).card from rfl)
  obtain ⟨u,hv,hm',ha⟩ := return_log_ramp hs' hu (Nat.minFac_prime (n:=z) (by omega)) hm hp hh
  obtain ⟨k,t,hw,hk,hc⟩ := return_rung_split hi hm'
  have h₃ : z≤2^(t+12*k)*(s-1) := by
    have h₄ : z<2^(Nat.log 2 z+1) := Nat.lt_pow_succ_log_self (by decide) _
    have h₅ : 2^i<s := by
      apply Nat.lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega : s≠0))
      intro he
      have hd : 2∣s := by rw [←he];exact dvd_pow_self _ (by omega : i≠0)
      have : Nat.Prime s := Nat.minFac_prime (n:=z) (by omega)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two this).mp hd
      omega
    apply Nat.le_trans h₄.le
    rw [←hw,Nat.pow_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₄ : a (2^(12*k)*q) ≤ (Q 2 z^8*packCeiling z^u)^k*a q := by
    rcases hc with h₄|⟨v,hv',hd⟩
    · rw [h₄];simp
    exact h.return_rung_cheap hz hb hs hf hr ho h₁ rfl hs' hv hv' hd
  have h₅ := Nat.mul_le_mul_left (Q 2 d)
    (h.return_log_rung_cost hz hb hs hf hr h₁ rfl ho h₃ h₄)
  exact h.return_grid_wallet hz hd hd' hq (h₅) (by
    refine Nat.le_trans (ha.budget (hv.elim Or.inr (fun h=>Or.inl h.2)) hw hk) ?_
    rw [Nat.mul_comm 3,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : z≠0)) _)

theorem Peak.return_grid_quartic (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hd : 1<d) (hd' : d≤z) : Q 2 d*Q z q≤a q := by
  rcases Nat.lt_or_ge z.minFac 64 with hl|hl
  · by_cases he : z.minFac=37
    · exact h.return_mix_strict_grid hz hb hs hf hq hd hd' (by omega)
    exact h.return_pack_fourth hz hb hs hf hq (by omega) he hd hd'
  rcases Nat.lt_or_ge z.minFac 4096 with hu|hu
  · exact h.return_rung_strict_grid hz hb hs hf hq hd hd' hl hu
  exact h.return_ladder_strict_grid hz hb hs hf hq hd hd' hu

end A211384Rounding
#print axioms A211384Rounding.Peak.return_ladder_strict_grid
#print axioms A211384Rounding.Peak.return_rung_strict_grid
#print axioms A211384Rounding.Peak.return_grid_quartic
