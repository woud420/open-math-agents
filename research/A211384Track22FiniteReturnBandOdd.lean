import A211384Track22FiniteReturnBandCases

/-!
# Using the inexpensive branch forced by the least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_band_steep (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^161≤q^41) (hd : 1<d) (hl : d≤z) (he : s*x=z) (hr : s=z.minFac)
    (ho : ¬2∣z) (hi : i=Nat.log 2 s) (hj : j=Nat.log 2 z)
    (hm : m=(x.primeFactors.erase s).card) (ha : 2^i<s) (ht : i*m+i≤j)
    (hi' : 7≤ i) (hw : ReturnSteep i j m) :
    Q 2 d*Q z q≤a q := by
  have hq' := return_band_hq h.base hq
  have hv : 2^7≤2^i := Nat.pow_le_pow_right (by decide) hi'
  have hp : Nat.Prime s := by rw [hr];exact Nat.minFac_prime (by omega)
  have hu : 131≤s := by
    have : 128<s := Nat.lt_of_le_of_lt hv ha
    by_contra! hh
    interval_cases s <;> revert hp <;> decide
  obtain ⟨k,t,ht',hk,hk'⟩ := return_rung_split (by omega : 6≤ i) ht
  have hx := return_band_dyad ha hj (by omega : 12*k+t+i=j+1)
  have h₁ : a (2^(12*k)*q)≤(Q 2 z^8*packCeiling z^5)^k*a q := by
    rcases hk' with hi|⟨v,hv',hd⟩
    · rw [hi];simp
    exact h.return_rung_cheap hz hc hs hf hq' ho he hr (by omega) (.inr ⟨hu,rfl⟩)
      (by rwa [←hm]) (by rwa [←hi])
  have hy := h.return_log_rung_cost hz hc hs hf hq' he hr ho hx h₁
  rw [←hm,←hi] at hy
  refine h.return_octave_gradient hz hd hl (by decide : 0<1)
    (j:=m+8*k) (k:=m+8*k) (t:=i*m+t+5*k) (by simpa using hy) (by omega) ?_
  exact return_band_power (by omega) hq (by
    rw [←hj];unfold ReturnSteep at hw;rw [←hk] at hw;omega)

theorem Peak.return_band_odd (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^161≤q^41) (hd : 1<d) (hl : d≤z) (hu : 32≤z.minFac) :
    Q 2 d*Q z q≤a q := by
  let s := z.minFac
  let i := Nat.log 2 s
  let j := Nat.log 2 z
  let x := z/s
  let m := (x.primeFactors.erase s).card
  have hi : 5≤ i := Nat.le_log_of_pow_le (by decide) hu
  have he : s*x=z := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have ho : ¬2∣z := fun hv=>by have := Nat.minFac_le_of_dvd (by decide : 2≤2) hv;omega
  have ha : 2^i<s := by
    apply Nat.lt_of_le_of_ne (Nat.pow_log_le_self 2 (by unfold s;omega))
    intro hx
    exact ho (Nat.dvd_trans (by rw [←hx];exact dvd_pow_self _ (by omega : i≠0) : 2∣s)
      (Nat.minFac_dvd _))
  obtain ⟨S,hv,hv',hh⟩ := return_log_factor_set hz rfl he
    (show m=(x.primeFactors.erase s).card from rfl)
  have ht : i*m+i≤j := return_log_factor_lower hv hv' (fun y hy=>Nat.lt_of_lt_of_le ha (hh _ hy).2)
  by_cases hw : ReturnPlain i j m
  · exact h.return_band_plain hz hc hs hf hq hd hl he rfl ho rfl rfl rfl ha ht hw
  by_cases hy : j+4< i*m+i+(m+1)
  · rcases return_band_near hi ht hy with hu|hu
    · exact h.return_band_compact hz hc hs hf hq hd hl he rfl ho rfl rfl rfl ha
        (by decide : 1≤2) (by decide : 0<4) hu
    exact h.return_band_compact hz hc hs hf hq hd hl he rfl ho rfl rfl rfl ha
      (by decide : 1≤2) (by decide : 0<8) hu
  by_cases hx : i≤6
  · exact h.return_band_compact hz hc hs hf hq hd hl he rfl ho rfl rfl rfl ha
      (by decide : 2≤2) (by decide : 0<4) (return_band_mid hi hx (Nat.le_of_not_lt hy) ht hw)
  exact h.return_band_steep hz hc hs hf hq hd hl he rfl ho rfl rfl rfl ha ht
    (by omega) (return_band_far (by omega) (Nat.le_of_not_lt hy) ht hw)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_band_steep
#print axioms A211384Rounding.Peak.return_band_odd
