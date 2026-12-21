import A211384Track22FiniteReturnLogEven

/-!
# Logarithmic cost with one spare tripling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_log_terms (hz : 1140≤z) (hs : s=z.minFac) (he : s*x=z)
    (hu : s≤63) (hn : s≠37) :
    ∃ t, z-1≤2^t*(s-1) ∧
      3^(1+(Nat.log 2 s+1)*(x.primeFactors.erase s).card+t)≤z^3 := by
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
  have ht : Nat.Prime s := by rw [hs];exact Nat.minFac_prime (by omega)
  have hl := ht.two_le
  by_cases hh : s=2
  · unfold S at hp hr
    rw [hh] at hp hr ⊢
    exact return_log_even hz hp hr
  apply return_log_round (by omega) (by omega)
  exact Nat.le_trans (return_log_table ht (by omega) hu hn hr)
    (Nat.mul_le_mul_left _ (by rw [←Nat.mul_pow];exact Nat.pow_le_pow_left hp _))

theorem Peak.return_log_terms (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : z<q) (hu : z.minFac≤63) (hn : z.minFac≠37) :
    ∃ m, 3^(1+m)≤z^3 ∧ Q z q≤packCeiling z^m := by
  obtain ⟨t,ht,hm⟩ := A211384Rounding.return_log_terms
    (return_initial hz (h.step_strict (by omega) hb hs hf)) rfl
    (Nat.mul_div_cancel' (Nat.minFac_dvd _)) hu hn
  rw [Nat.add_assoc] at hm
  exact ⟨_,hm,h.return_log_cost hz hb hs hf hq (Nat.mul_div_cancel' (Nat.minFac_dvd _)) rfl ht⟩

end A211384Rounding
#print axioms A211384Rounding.return_log_terms
#print axioms A211384Rounding.Peak.return_log_terms
