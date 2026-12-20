import A211384Track22FiniteTieForceLimit

/-!
# A three-quarter power estimate for the simultaneous losses of small origins
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_paid_fraction (hi : i∣x) (hh : ¬a (p*i)∣a x) (hx : 0<x)
    (hl : (3*i)^12<x) :
    4*tieTotal x≤6*(∑ r ∈ tiePaid p x i, tieWeight x r) := by
  have h₁ := Nat.pow_le_pow_left (tie_owed_bound hi hh hx) 6
  rw [←Nat.pow_mul,←Nat.pow_mul] at h₁
  have h₂ := Nat.lt_of_le_of_lt h₁ (Nat.lt_of_lt_of_le hl (tie_total_upper hx))
  have h₃ : (∑ r ∈ tieOwed p x i, tieWeight x r)*6<2*tieTotal x :=
    Nat.lt_of_not_ge (fun hg=>Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hg) h₂)
  have h₄ : (∑ r ∈ tiePaid p x i, tieWeight x r)+(∑ r ∈ tieOwed p x i, tieWeight x r)=tieTotal x :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  omega

theorem tie_weighted_fraction (hp : 1<p) (hi : i∣x) (hh : ¬a (p*i)∣a x)
    (hx : 0<x) (hl : (3*i)^12<x) :
    tieAt p x i^(4*tieTotal x)∣tieWeighted p x^3 := by
  have ht := tie_paid_fraction hi hh hx hl
  apply Nat.dvd_trans (Nat.pow_dvd_pow (tieAt p x i) ht)
  rw [show 6=2*3 by decide, Nat.mul_right_comm, Nat.pow_mul _ _ 3]
  apply pow_dvd_pow_of_dvd
  rw [Finset.mul_sum,←Finset.prod_pow_eq_pow_sum]
  apply Nat.dvd_trans _ (show (∏ r ∈ tiePaid p x i, tieFee p x r^(2*tieWeight x r))∣
      tieWeighted p x from
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..))
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ hr=>pow_dvd_pow_of_dvd
    (tie_fee_cover hp hi hx hr) _

def tieCommon (p x : Nat) := tieRoot (4*tieTotal x) (tieWeighted p x^3)

theorem tie_common_positive (hp : 1<p) (x : Nat) : 0<tieCommon p x :=
  (tie_root_charge (Nat.pow_pos (tie_weighted_positive hp x)) _).1

theorem tie_total_pos (hx : 1<x) : 0<tieTotal x := by
  by_contra! hh
  have := tie_total_upper (by omega : 0<x)
  rw [show tieTotal x=0 by omega,Nat.mul_zero,Nat.pow_zero] at this
  omega

theorem tie_common_all (hp : 1<p) (hx : 1<x) (hi : i∣x) (hl : (3*i)^12<x) :
    a (p*i)∣tieCommon p x*a x := by
  have ht := tie_total_pos hx
  have hx' : 0<x := by omega
  by_cases hh : a (p*i)∣a x
  · exact Nat.dvd_trans hh (Nat.dvd_mul_left ..)
  exact (residual_spec (positive (Nat.mul_pos (by omega : 0<p)
    (Nat.pos_of_dvd_of_pos hi hx')))).mp
    (tie_weighted_root (tie_at_pos (by omega) (Nat.pos_of_dvd_of_pos hi hx'))
      (Nat.pow_pos (tie_weighted_positive hp _)) (by omega)
      (tie_weighted_fraction hp hi hh hx' hl))

end A211384Rounding
#print axioms A211384Rounding.tie_paid_fraction
#print axioms A211384Rounding.tie_weighted_fraction
#print axioms A211384Rounding.tie_common_positive
#print axioms A211384Rounding.tie_total_pos
#print axioms A211384Rounding.tie_common_all
