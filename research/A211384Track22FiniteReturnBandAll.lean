import A211384Track22FiniteReturnBandLowEven

/-!
# The uniform 161/41 bound for all denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_band_even_power (hz : z≠0) (hq : z^161≤q^41) (ht : 5≤t)
    (hi : 42+65*t≤120*Nat.log 2 z) :
    2*(3^t+3)*z≤q := by
  have hp := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hz) 120
  rw [←Nat.pow_mul,Nat.mul_comm (Nat.log 2 z)] at hp
  have hv : (2*(3^t+3))^41≤z^120 := by
    have hu : (2*(3^t+3))^41≤2^(42+65*t) := by
      clear hi
      induction t,ht using Nat.le_induction with
      | base => decide +kernel
      | succ t _ ih =>
        rw [Nat.pow_succ 3,Nat.mul_succ 65,←Nat.add_assoc,Nat.pow_add _ _ 65]
        apply Nat.le_trans _ (Nat.mul_le_mul ih (by decide : 3^41≤2^65))
        rw [←Nat.mul_pow]
        exact Nat.pow_le_pow_left (by omega) _
    exact Nat.le_trans hu (Nat.le_trans (Nat.pow_le_pow_right (by decide) hi) hp)
  by_contra! ht
  have := Nat.pow_lt_pow_left ht (by decide : 41≠0)
  rw [Nat.mul_pow] at this
  have h₁ := Nat.mul_le_mul_right (z^41) hv
  rw [←Nat.pow_add] at h₁
  exact Nat.not_le_of_lt this (Nat.le_trans h₁ hq)

theorem Peak.return_band_even (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^161≤q^41) (hd : 1<d) (hl : d≤z) (hu : z.minFac=2) :
    Q 2 d*Q z q≤a q := by
  let x := z/2
  have he : 2*x=z := Nat.mul_div_cancel' (by rw [←hu];exact Nat.minFac_dvd _)
  let S := x.primeFactors.erase 2
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<2*x)
  have hv₀ : (∏ r∈S, r)∣x := Nat.dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 x.primeFactors))
    (Nat.prod_primeFactors_dvd _)
  have hp := Nat.mul_le_mul_left 2 (Nat.le_of_dvd hx hv₀)
  rw [he] at hp
  have hr (r : Nat) (h : r∈S) : Nat.Prime r ∧ 2<r := by
    obtain ⟨hne,hw⟩ := Finset.mem_erase.mp h
    obtain ⟨ht,_,_⟩ := Nat.mem_primeFactors.mp hw
    exact ⟨ht,Nat.lt_of_le_of_ne ht.two_le (Ne.symm hne)⟩
  have hh := h.return_log_cost hz hc hs hf (return_band_hq h.base hq) he hu.symm
    (t:=Nat.log 2 z+1) (by rw [show 2-1=1 by decide,Nat.mul_one]
                           exact Nat.le_trans (Nat.sub_le ..)
                             (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) z)))
  rw [show Nat.log 2 2=1 by decide] at hh
  apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
  change Q 2 d*packCeiling z^(2*S.card+(Nat.log 2 z+1))≤a q
  apply h.return_band_gradient hz hd hl
  have hz' := return_initial hz (h.step_strict (by omega) hc hs hf)
  have hj : 10≤Nat.log 2 z := Nat.le_log_of_pow_le (by decide) (by omega)
  rcases return_band_even_numbers hz' hr hp with ht|⟨hm,h₀,h₁⟩|ht|ht
  · exact return_band_even_power (by omega) hq (by omega) (by omega)
  · rw [hm]; exact return_band_even_special hq h₀ h₁
  · exact return_band_even_power (by omega) hq (by omega) (by omega)
  exact return_band_even_power (by omega) hq (by omega) (by omega)

theorem Peak.return_band_all (h : Peak 2 q z) (hz : 26≤z) (hc : 0<c)
    (hs : (test 2 q z).oneSided c) (hf : (test 2 q z).fits c)
    (hq : z^161≤q^41) (hd : 1<d) (hl : d≤z) :
    Q 2 d*Q z q≤a q := by
  have ht := (Nat.minFac_prime (by omega : z≠1)).two_le
  rcases Nat.lt_or_ge z.minFac 32 with hu|hu
  · by_cases h₀ : z.minFac=2
    · exact h.return_band_even hz hc hs hf hq hd hl h₀
    exact h.return_band_small hz hc hs hf hq hd hl hu (by omega)
  exact h.return_band_odd hz hc hs hf hq hd hl hu

end A211384Rounding
#print axioms A211384Rounding.return_band_even_power
#print axioms A211384Rounding.Peak.return_band_even
#print axioms A211384Rounding.Peak.return_band_all
