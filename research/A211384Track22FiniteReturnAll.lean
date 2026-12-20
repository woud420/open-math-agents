import A211384Track22FiniteReturnGrowth
import A211384Track22FiniteReturnDescent

/-!
# An exceptional prime above a polylogarithmic multiplier threshold at every reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnFactor (p z b : Nat) :=
  ∃ r∈z.primeFactors,r≠p ∧ r^b<spanRisePart p z r

theorem return_full_quot (hp : IsPrime p) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (hb : 0<b)
    (ht : ∀ r∈z.primeFactors,r≠p → spanRisePart p z r∣b) :
    Q p z≤b := by
  have hm := hp.large
  have hl : RungEarly p z z b := by
    intro r hr _ hh
    exact (residual_spec (positive (Nat.mul_pos (by omega : 0<p) (tie_mass_div hr).1))).mp
      (ht r hr hh)
  have hr := rung_rest_quot hp hz ha hl
  have he : rungRest p z z=∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨hf,hv⟩ := Finset.mem_filter.mp hr
    have := Nat.le_of_dvd hz (Nat.mem_primeFactors.mp hf).2.1
    have := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=z))
      (Nat.pow_le_pow_left (by omega : 2≤p) _)
    omega
  rw [he,Finset.prod_empty,Nat.mul_one] at hr
  exact Nat.le_of_dvd hb hr

theorem return_all_prod (hp : IsPrime p) (hz : 0<z) (ha : a (p*z)=modulus (p*z)) :
    Q p z≤∏ r∈z.primeFactors, spanRisePart p z r := by
  have hl := Nat.zero_lt_of_lt hp.large
  apply return_full_quot hp hz ha
  · exact Finset.prod_pos (fun _ hr=>Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (positive (Nat.mul_pos hl (tie_mass_div hr).1)))
  exact fun r hr _=>Finset.dvd_prod_of_mem _ hr

theorem Prior.return_factor (h : Prior n) (hp : IsPrime p) (hs : 3≤p)
    (hz : 12≤z) (hn : p*z≤n) (hd : 12≤dilationDepth z)
    (ha : a (p*z)=modulus (p*z)) (ht : returnThreshold z b≤p) :
    ReturnFactor p z b := by
  have hq := h.return_threshold hs hz hn hd ht
  unfold ReturnFactor
  by_contra! he
  let e := z.primeFactors.erase p
  let f := spanRisePart p z
  have h₀ := return_full_quot hp (by omega : 0<z) ha (b:=∏ r∈e,f r)
    (Finset.prod_pos (fun _ hr=>Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (positive (Nat.mul_pos (by omega : 0<p) (tie_mass_div (Finset.mem_erase.mp hr).2).1))))
    (fun r hr hv=>Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hv,hr⟩))
  have h₁ : ∏ r∈e,f r≤∏ r∈e,r^b :=
    Finset.prod_le_prod' fun r hr=>he r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1
  rw [Finset.prod_pow] at h₁
  exact Nat.not_lt_of_ge (Nat.le_trans h₀ (Nat.le_trans h₁
    (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega : 0<z) (Nat.dvd_trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
      (Nat.prod_primeFactors_dvd z))) _))) hq

theorem Peak.return_factor_descent (h : Peak p q z) (hz : 27≤z) (hq : 3≤q)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hd : 12≤dilationDepth z) (ht : returnThreshold z b≤q)
    (hh : ¬ReturnFactor q z b) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  exact hh (h.before.return_factor h.pair.right hq (by omega) (by
    rw [Nat.mul_assoc];exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt h.pair.left.large)) hd
    (h.step_resets (by omega) (by omega) hs hf).2.2 ht)

end A211384Rounding
#print axioms A211384Rounding.return_full_quot
#print axioms A211384Rounding.return_all_prod
#print axioms A211384Rounding.Prior.return_factor
#print axioms A211384Rounding.Peak.return_factor_descent
