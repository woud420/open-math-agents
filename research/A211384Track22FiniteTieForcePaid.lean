import A211384Track22FiniteTieForceOwed

/-!
# More than half the deletion weight covers each sufficiently small source
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_owed_bound (hi : i∣x) (hh : ¬a (p*i)∣a x) (hx : 0<x) :
    2^(∑ r ∈ tieOwed p x i, tieWeight x r)≤(3*i)^2 := by
  have hv := Nat.pos_of_dvd_of_pos hi hx
  have hm : tieOwed p x i ⊆ ((3*i)^2).primeFactors := by
    intro r hr
    have hr' := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1
    have hh' := hr'.1.factorization_pos_of_dvd hr'.2.2 hr'.2.1
    have ht := Nat.pow_dvd_pow r (show 1≤x.factorization r by omega)
    rw [Nat.pow_one] at ht
    exact Nat.mem_primeFactors.mpr ⟨hr'.1,Nat.dvd_trans ht (tie_owed_missing hi hh hr),by positivity⟩
  let y := (3*i)^2
  have hy : 0<y := Nat.pow_pos (by omega)
  rw [←Finset.prod_pow_eq_pow_sum]
  apply Nat.le_trans _ (Nat.le_of_dvd hy (show (∏ r ∈ tieOwed p x i, r^y.factorization r)∣y by
    conv => rhs;rw [Nat.prod_primeFactors_pow_factorization hy.ne']
    exact Finset.prod_dvd_prod_of_subset _ _ _ hm))
  apply Finset.prod_le_prod'
  intro r hr
  have hr' := Nat.mem_primeFactors.mp (hm hr)
  have ht := (hr'.1.pow_dvd_iff_le_factorization hy.ne').mp (tie_owed_missing hi hh hr)
  exact Nat.le_trans (Nat.log2_self_le (Nat.pow_pos hr'.1.pos).ne')
    (Nat.pow_le_pow_right hr'.1.pos ht)

theorem tie_paid_weight (hi : i∣x) (hh : ¬a (p*i)∣a x) (hx : 0<x)
    (hl : (3*i)^8<x) :
    tieTotal x<2*(∑ r ∈ tiePaid p x i, tieWeight x r) := by
  have h₁ := Nat.pow_le_pow_left (tie_owed_bound hi hh hx) 4
  rw [←Nat.pow_mul,←Nat.pow_mul] at h₁
  have h₂ := Nat.lt_of_le_of_lt h₁ (Nat.lt_of_lt_of_le hl (tie_total_upper hx))
  have h₃ : (∑ r ∈ tieOwed p x i, tieWeight x r)*4<2*tieTotal x :=
    Nat.lt_of_not_ge (fun hg=>Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hg) h₂)
  have h₄ : (∑ r ∈ tiePaid p x i, tieWeight x r)+(∑ r ∈ tieOwed p x i, tieWeight x r)=tieTotal x :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  omega

end A211384Rounding
#print axioms A211384Rounding.tie_owed_bound
#print axioms A211384Rounding.tie_paid_weight
