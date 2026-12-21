import A211384Track22FiniteGreedyOriginWideTallResidual

/-!
# A large power among any limited set of residual primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_tall_large (hx : 0<x) (hv : 0<v) (hy : 0<y)
    (hh : w*x<y) (hd : residual y x∣v)
    (h₂ : 0<b) (hb : b^v.primeFactors.card≤w) :
    ∃ t∈v.primeFactors,b<t^(y.factorization t-x.factorization t) := by
  let u := residual y x
  have hu := Nat.pos_of_dvd_of_pos (residual_dvd y x) hy
  have h₁ : w<u := by
    apply Nat.lt_of_mul_lt_mul_right (a:=x)
    exact lt_of_lt_of_le hh (Nat.le_of_dvd (Nat.mul_pos hu hx)
      ((residual_spec hy).mp (Nat.dvd_refl _)))
  by_contra! hn
  have h₃ := Nat.primeFactors_mono hd hv.ne'
  apply Nat.not_le_of_gt h₁
  apply le_trans _ (le_trans (Nat.pow_le_pow_right h₂ (Finset.card_le_card h₃)) hb)
  conv_lhs => unfold u;rw [Nat.prod_primeFactors_pow_factorization hu.ne']
  apply Finset.prod_le_pow_card
  intro t ht
  rw [joint_value_residual hy hx]
  exact hn _ (h₃ ht)

end A211384Rounding
#print axioms A211384Rounding.origin_tall_large
