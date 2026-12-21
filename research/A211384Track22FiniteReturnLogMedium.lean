import A211384Track22FiniteReturnLogChartResult

/-!
# Excluding odd ties for the remaining medium least primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_rung_strict (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z^4≤q) (hl : 64≤z.minFac) (hu : z.minFac<4096) : Q 2 z<Q 2 (z-1) := by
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
  have h₅ := Nat.mul_le_mul_left (Q 2 z)
    (h.return_log_rung_cost hz hb hs hf hr h₁ rfl ho h₃ h₄)
  rw [←Nat.mul_assoc,←Nat.pow_succ'] at h₅
  refine Nat.le_trans h₅ (h.return_log_both hz hq ht ?_)
  refine Nat.le_trans (ha.budget (hv.elim Or.inr (fun h=>Or.inl h.2)) hw hk) ?_
  rw [Nat.mul_comm 3,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : z≠0)) _

end A211384Rounding
#print axioms A211384Rounding.Peak.return_rung_strict
