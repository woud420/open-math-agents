import A211384Track22FiniteReturnBandLow

/-!
# A strict predecessor inequality at every odd base above the subquartic cutoff
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_band_small (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^161≤q^41) (hd : 1<d) (hl : d≤z) (hu : z.minFac<32) (h₀ : 3≤z.minFac) :
    Q 2 d*Q z q≤a q := by
  let s := z.minFac
  let i := Nat.log 2 s
  let j := Nat.log 2 z
  let x := z/s
  let m := (x.primeFactors.erase s).card
  have hi : 1≤ i := Nat.le_log_of_pow_le (by decide) (by unfold s;omega)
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
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have hv₀ : (∏ r∈x.primeFactors.erase s, r)∣x := Nat.dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset s x.primeFactors))
    (Nat.prod_primeFactors_dvd _)
  have h₁ := Nat.mul_le_mul_left s (Nat.le_of_dvd hx hv₀)
  rw [he] at h₁
  apply h.return_band_plain hz hc hs hf hq hd hl he rfl ho rfl rfl rfl ha ht
  apply return_band_small_primes (return_initial hz (h.step_strict (by omega) hc hs hf)) _ h₁
    (Nat.minFac_prime (by omega : z≠1)) h₀ hu
  intro r hr
  obtain ⟨hne,hw⟩ := Finset.mem_erase.mp hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hw
  refine ⟨hp,Nat.lt_of_le_of_ne ?_ (Ne.symm hne)⟩
  apply Nat.minFac_le_of_dvd hp.two_le
  exact Nat.dvd_trans hd (by rw [←he];exact Nat.dvd_mul_left ..)

theorem Peak.return_band_strict (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^161≤q^41) (ho : ¬2∣z) :
    Q 2 z<Q 2 (z-1) := by
  have ht := (Nat.minFac_prime (by omega : z≠1)).two_le
  have hl : 3≤z.minFac :=
    Nat.lt_of_le_of_ne ht (fun he=>ho (by rw [he];exact Nat.minFac_dvd _))
  apply Nat.lt_of_not_ge
  intro he
  apply ho
  apply (h.tie_price hz hc hs hf he (return_band_hq h.base hq) ?_).1
  rcases Nat.lt_or_ge z.minFac 32 with hu|hu
  · exact h.return_band_small hz hc hs hf hq (by omega) le_rfl hu hl
  exact h.return_band_odd hz hc hs hf hq (by omega) le_rfl hu

end A211384Rounding
#print axioms A211384Rounding.Peak.return_band_small
#print axioms A211384Rounding.Peak.return_band_strict
