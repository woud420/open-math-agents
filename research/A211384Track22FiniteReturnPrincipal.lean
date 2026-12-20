import A211384Track22FiniteReturnBound

/-!
# One deletion pays for a full power of the predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_attain (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z))
    (hd : s∣Q p z) (ht : s.primeFactors.card≤k)
    (hk : 0<k) (hb : b<c*s) (hc : c≤b) :
    ∃ r∈z.primeFactors, r≠p ∧ b<c*spanRisePart p z r^k := by
  obtain ⟨e,he,hl,hv⟩ := return_support hp hz ha hd
  have hu := Nat.zero_lt_of_lt hp.large
  have hw : e⊆z.primeFactors := Finset.Subset.trans he (Finset.erase_subset _ _)
  have h₁ := Nat.le_of_dvd (Finset.prod_pos fun r hr=>Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos hu (tie_mass_div (hw hr)).1))) hv
  by_contra! hn
  have hh : ∏ r∈e,c*spanRisePart p z r^k≤b^e.card := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' fun r hr=>hn r (hw hr) (Finset.mem_erase.mp (he hr)).1
  have hv := Nat.mul_le_mul hh (Nat.pow_le_pow_left hc (k-e.card))
  have ht' := le_trans hl ht
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow,Nat.mul_right_comm,
    ←Nat.pow_add,←Nat.pow_add,Nat.add_sub_of_le ht',←Nat.mul_pow] at hv
  exact Nat.not_lt_of_ge hv (Nat.pow_lt_pow_left
    (Nat.lt_of_lt_of_le hb (Nat.mul_le_mul_left _ h₁)) hk.ne')

def ReturnExceptional (p z k c b : Nat) :=
  ∃ r∈z.primeFactors,r≠p ∧ r≤(if p=2 ∧ k≠1 then 2^(k+1)-1 else p^k) ∧
    b<c*spanRisePart p z r^k

theorem Prior.return_exception (h : Prior n) (hp : IsPrime p) (hz : 27≤z) (hn : z≤n)
    (hs : SmallFour z) (ha : a (p*z)=modulus (p*z))
    (hd : s∣Q p z) (ht : s.primeFactors.card≤k)
    (hk : 0<k) (hb : a (z-1)<c*s) (hc : c≤6) :
    ReturnExceptional p z k c (a (z-1)) := by
  obtain ⟨r,hr,hi,hv⟩ := return_attain hp (by omega) ha hd ht hk hb (by
    have := step_base_size (by omega : 26≤z);omega)
  refine ⟨r,hr,hi,?_,hv⟩
  by_contra! he
  obtain ⟨hm,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have h₁ := (tie_mass_div hr).1
  have hu := Nat.mul_div_cancel' hd
  obtain ⟨hx,hx'⟩ := small_four_not_prime (prime_iff.mpr hm) h₁ (by rwa [hu])
  have h₂ : z/r≠2 := fun hh=>hx' (by rw [hh];exact twoPrime)
  have h₃ : z/r≠3 := fun hh=>hx' (by rw [hh];exact threePrime)
  have hl : c≤a (z/r) := le_trans hc (by
    rw [←show a 4=6 by decide];exact term_mono (by omega))
  have hw := h.return_charge_single hp hz hn (k:=k) (show ¬Nat.Prime z from by
    intro hf
    rcases (prime_iff.mpr hf).factors r hd with hh|hh
    · have := hm.one_lt;omega
    · rw [hh,Nat.div_self (by omega)] at hx;omega) (Finset.mem_erase.mpr ⟨hi,hr⟩)
  rw [Nat.mul_comm c] at hv
  exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ hl) (hw he)) hv

end A211384Rounding
#print axioms A211384Rounding.return_attain
#print axioms A211384Rounding.Prior.return_exception
