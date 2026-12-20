import A211384Track22FiniteTieForceFee

/-!
# A single divisor pays for all small sources simultaneously
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_weighted_cover (hp : 1<p) (hi : i∣x) (hh : ¬a (p*i)∣a x)
    (hx : 0<x) (hl : (3*i)^8<x) :
    tieAt p x i^(tieTotal x+1)∣tieWeighted p x := by
  have ht := tie_paid_weight hi hh hx hl
  apply Nat.dvd_trans (Nat.pow_dvd_pow (tieAt p x i) ht)
  rw [Finset.mul_sum,←Finset.prod_pow_eq_pow_sum]
  apply Nat.dvd_trans _ (show (∏ r ∈ tiePaid p x i, tieFee p x r^(2*tieWeight x r))∣
      tieWeighted p x from
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..))
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ hr=>pow_dvd_pow_of_dvd
    (tie_fee_cover hp hi hx hr) _

theorem tie_weighted_one (hp : 1<p) (hi : i∣x)
    (hx : 0<x) (hl : (3*i)^8<x) :
    a (p*i)^(tieTotal x+1)∣tieWeighted p x*a x^(tieTotal x+1) := by
  by_cases hh : a (p*i)∣a x
  · exact Nat.dvd_trans (pow_dvd_pow_of_dvd hh _) (Nat.dvd_mul_left ..)
  have ht := tie_weighted_cover hp hi hh hx hl
  have hv := (residual_spec (positive (Nat.mul_pos (by omega : 0<p)
    (Nat.pos_of_dvd_of_pos hi hx)))).mp (Nat.dvd_refl (tieAt p x i))
  apply Nat.dvd_trans (pow_dvd_pow_of_dvd hv _)
  rw [Nat.mul_pow]
  exact Nat.mul_dvd_mul_right ht _

theorem tie_weighted_root (hu : 0<u) (hv : 0<v) (hk : 0<k)
    (hh : u^k∣v) :
    u∣∏ t ∈ v.primeFactors, t^(v.factorization t / k) := by
  · rw [Nat.prod_primeFactors_pow_factorization hu.ne']
    have ht := Nat.pow_dvd_pow u (show 1≤k by omega)
    rw [Nat.pow_one] at ht
    have h₁ := Nat.dvd_trans ht hh
    have h₂ := Nat.primeFactors_mono h₁ hv.ne'
    apply Nat.dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ h₂)
    apply Finset.prod_dvd_prod_of_dvd
    intro t _
    apply Nat.pow_dvd_pow
    rw [Nat.le_div_iff_mul_le hk,Nat.mul_comm]
    have hl := Nat.factorization_le_iff_dvd (Nat.pow_pos hu (n:=k)).ne' hv.ne'
    have he := hl.mpr hh t
    rwa [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at he

end A211384Rounding
#print axioms A211384Rounding.tie_weighted_cover
#print axioms A211384Rounding.tie_weighted_one
#print axioms A211384Rounding.tie_weighted_root
