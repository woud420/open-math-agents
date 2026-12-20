import A211384Track22FiniteTieForceChunk

/-!
# The cost of missing larger deletions is at most the source times a fixed constant
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_hidden_bound (hi : i∣x) (hx : 0<x) (w : Nat) :
    (∏ r ∈ tieHidden x w i, r^x.factorization r)∣w.factorial^w*i := by
  let y := w.factorial^w*i
  have hy : 0<y := Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _)) (Nat.pos_of_dvd_of_pos hi hx)
  have hm : tieHidden x w i ⊆ y.primeFactors := by
    intro r hr
    have hr' := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1
    have hh' := hr'.1.factorization_pos_of_dvd hr'.2.2 hr'.2.1
    have ht := Nat.pow_dvd_pow r (show 1≤x.factorization r by omega)
    rw [Nat.pow_one] at ht
    exact Nat.mem_primeFactors.mpr ⟨hr'.1,Nat.dvd_trans ht (tie_hidden_dvd hi hr),hy.ne'⟩
  apply Nat.dvd_trans _ (show (∏ r ∈ tieHidden x w i, r^y.factorization r)∣y by
    conv => rhs;rw [Nat.prod_primeFactors_pow_factorization hy.ne']
    exact Finset.prod_dvd_prod_of_subset _ _ _ hm)
  apply Finset.prod_dvd_prod_of_dvd
  intro r hr
  have hr' := Nat.mem_primeFactors.mp (hm hr)
  exact Nat.pow_dvd_pow _ ((hr'.1.pow_dvd_iff_le_factorization hy.ne').mp (tie_hidden_dvd hi hr))

theorem tie_visible_bound (hi : i∣x) (hx : 0<x) (w : Nat) :
    x≤2^(2*(∑ r ∈ tieVisible x w i, tieWeight x r))*(w.factorial^w*i) := by
  have h₁ := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (Nat.factorial_pos _))
    (Nat.pos_of_dvd_of_pos hi hx)) (tie_hidden_bound hi hx w)
  have h₂ : (∏ r ∈ tieVisible x w i, r^x.factorization r)*
      (∏ r ∈ tieHidden x w i, r^x.factorization r)=x :=
    Eq.trans (Finset.prod_filter_mul_prod_filter_not _ _ _) (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  apply Nat.le_trans (Nat.le_of_eq h₂.symm)
  apply Nat.mul_le_mul _ h₁
  rw [Finset.mul_sum,←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro r hr
  have hh := Nat.lt_log2_self (n:=r^x.factorization r)
  have ht := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1
  have hl := Nat.le_self_pow (ht.1.factorization_pos_of_dvd ht.2.2 ht.2.1).ne' r
  have hw := ht.1.two_le
  have hv : 0<tieWeight x r := by
    unfold tieWeight
    by_contra! hv
    rw [show (r^x.factorization r).log2=0 by omega] at hh
    omega
  exact Nat.le_trans hh.le (Nat.pow_le_pow_right (by decide)
    (by unfold tieWeight at *;omega))

end A211384Rounding
#print axioms A211384Rounding.tie_hidden_bound
#print axioms A211384Rounding.tie_visible_bound
