import A211384Track22FiniteTieForceSquare

/-!
# Bounding a weighted product of all allowed deletion charges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieFee (p x r : Nat) := if tieAllowed p x r then Q p (x/tieHalf x r) else 1

def tieWeighted (p x : Nat) :=
  ∏ r ∈ x.primeFactors, tieFee p x r^(2*tieWeight x r)

theorem tie_fee_positive (hp : 1<p) (hr : r∈x.primeFactors) :
    0<tieFee p x r := by
  unfold tieFee
  split
  · have ht := tie_half_bounds hr
    have hh := Nat.mem_primeFactors.mp hr
    exact q_pos (by omega) (Nat.div_pos (Nat.le_of_dvd (by omega : 0<x) ht.2.1)
      (Nat.lt_of_lt_of_le hh.1.pos ht.1))
  exact Nat.zero_lt_one

theorem tie_weighted_positive (hp : 1<p) (x : Nat) : 0<tieWeighted p x :=
  Finset.prod_pos fun _ hr=>Nat.pow_pos (tie_fee_positive hp hr)

theorem Prior.tie_weighted_price (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 0<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v)
    (hn : v<n) :
    a x^tieTotal x*tieWeighted p x≤(a u*a v)^tieTotal x := by
  have hp' := hp.1.large
  have hm := Nat.mul_le_mul_right x hp'
  have hi : ∀ r∈x.primeFactors, a x*tieFee p x r^2≤a u*a v := by
    intro r hr
    rw [tieFee]
    split
    · exact h.tie_square_cost hp hx hs hu hv hn hr (by assumption)
    rw [Nat.one_pow,Nat.mul_one]
    exact Nat.le_trans (term_mono (by omega : x≤u)) (Nat.le_mul_of_pos_right _ (positive (by omega)))
  rw [tieTotal,←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow_eq_pow_sum,
    tieWeighted,←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro r hr
  rw [Nat.pow_mul,←Nat.mul_pow]
  exact Nat.pow_le_pow_left (hi r hr) _

theorem tie_fee_cover (hp : 1<p) (hi : i∣x) (hx : 0<x) (hr : r∈tiePaid p x i) :
    tieAt p x i∣tieFee p x r := by
  obtain ⟨ht,he,hd⟩ := Finset.mem_filter.mp hr
  have hv := Nat.pos_of_dvd_of_pos hi hx
  apply (residual_spec (positive (Nat.mul_pos (by omega : 0<p) hv))).mpr
  rw [tieFee,if_pos he]
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hd))
  rw [←quot]
  exact Nat.mul_dvd_mul_left _ (divides (Nat.div_dvd_of_dvd (tie_half_bounds ht).2.1))

end A211384Rounding
#print axioms A211384Rounding.tie_fee_positive
#print axioms A211384Rounding.tie_weighted_positive
#print axioms A211384Rounding.Prior.tie_weighted_price
#print axioms A211384Rounding.tie_fee_cover
