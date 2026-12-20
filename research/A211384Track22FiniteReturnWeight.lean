import A211384Track22FiniteReturnSupport

/-!
# Weights on the deletion primes that contribute to a quotient divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnRough (p z k : Nat) :=
  ∀ r∈z.primeFactors,r≠p → (if p=2 ∧ k≠1 then 2^(k+1)-1 else p^k)<r

theorem Prior.return_charge_single (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hc : ¬Nat.Prime z) (hr : r∈z.primeFactors.erase p) (ht : (if p=2 ∧ k≠1 then 2^(k+1)-1 else p^k)<r) :
    spanRisePart p z r^k*a (z/r)≤a (z-1) := by
  obtain ⟨_,hv⟩ := Finset.mem_erase.mp hr
  obtain ⟨hm,hd,_⟩ := Nat.mem_primeFactors.mp hv
  have hx := (tie_mass_div hv).1
  have he := Nat.mul_div_cancel' hd
  have hx' : 1<z/r := by
    by_contra! ha
    rw [show z/r=1 by omega,Nat.mul_one] at he
    exact hc (he ▸ hm)
  have h₁ := Nat.zero_lt_of_lt hp.large
  have hb : spanRisePart p z r∣Q p (z/r) := by
    apply (residual_spec (positive (Nat.mul_pos h₁ hx))).mpr
    rw [←quot p (z/r)]
    exact Nat.mul_dvd_mul_left _ (divides (Nat.div_dvd_of_dvd hd))
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.le_of_dvd (q_pos h₁ hx) hb) _))
  have hh := ht
  split at hh
  · obtain ⟨rfl,_⟩ := ‹p=2 ∧ k≠1›
    have hf : 2^(k+1)≤r := by omega
    have hg := Nat.mul_le_mul_right (z/r) hf
    rw [he,Nat.pow_succ,Nat.mul_assoc] at hg
    have hl := h.repeat_odd hx' (by decide : 0<1) (by decide) (v:=z-1) (m:=k)
      (by rw [show (1:Nat)+1=2 by decide];omega) (by omega)
    rwa [Nat.one_mul] at hl
  have hf := Nat.mul_lt_mul_of_pos_right hh hx
  rw [he] at hf
  by_cases hk : k=1
  · rw [hk,Nat.pow_one] at hf ⊢
    rw [quot]
    exact term_mono (by omega)
  have hm := hp.large
  have hg := h.tie_lift_repeat h₁ (odd_prime_not_even hp (by omega)) hx' (by decide : 0<1)
    (t:=k) (by rw [Nat.one_mul];omega)
  rw [Nat.one_mul] at hg
  exact le_trans hg (term_mono (by omega))

theorem Prior.return_charge (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hc : ¬Nat.Prime z) (hr : r∈z.primeFactors.erase p) (ht : ReturnRough p z k) :
    spanRisePart p z r^k*a (z/r)≤a (z-1) := by
  exact h.return_charge_single hp hz hn hc hr
    (ht r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1)

theorem return_weight {e : Finset Nat} (_hz : 0<z) (hl : e⊆z.primeFactors) :
    a (Nat.sqrt z)^(e.card-1)≤∏ r∈e, a (z/r) := by
  by_cases h : e.Nonempty
  · let i := e.max' h
    have hi : i∈e := e.max'_mem h
    rw [←Finset.card_erase_of_mem hi,←Finset.prod_const,←Finset.mul_prod_erase _ _ hi]
    apply le_trans _ (Nat.le_mul_of_pos_left _ (positive (tie_mass_div (hl hi)).1))
    apply Finset.prod_le_prod'
    intro j hj
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hj
    have hh : j< i := lt_of_le_of_ne (e.le_max' _ hm) hn
    have hu := Nat.mem_primeFactors.mp (hl hi)
    have hv := Nat.mem_primeFactors.mp (hl hm)
    have hg := (prime_iff.mpr hu.1).coprime_of_not_dvd (fun hd=>hn
      (((prime_iff.mpr hv.1).factors _ hd).resolve_left (Nat.ne_of_gt hu.1.one_lt)).symm)
    have ht := hg.dvd_of_dvd_mul_left (show i∣j*(z/j) by rw [Nat.mul_div_cancel' hv.2.1];exact hu.2.1)
    have := Nat.le_of_dvd (tie_mass_div (hl hm)).1 ht
    apply term_mono
    by_contra! he
    exact Nat.not_lt_of_ge (Nat.sqrt_le z) (lt_of_eq_of_lt (Nat.mul_div_cancel' hv.2.1).symm
      (Nat.mul_lt_mul_of_lt_of_lt (by omega) he))
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

end A211384Rounding
#print axioms A211384Rounding.Prior.return_charge_single
#print axioms A211384Rounding.Prior.return_charge
#print axioms A211384Rounding.return_weight
