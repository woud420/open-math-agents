import A211384Track22FiniteTieForceRoot

/-!
# A single weighted root controls all small origins
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def tieRoot (k v : Nat) := ∏ t ∈ v.primeFactors, t^(v.factorization t / k)

theorem tie_root_charge (hv : 0<v) (k : Nat) : 0<tieRoot k v ∧ tieRoot k v^k∣v := by
  constructor
  · exact Finset.prod_pos fun _ ht=>Nat.pow_pos (Nat.mem_primeFactors.mp ht).1.pos
  rw [tieRoot,←Finset.prod_pow]
  conv => rhs;rw [Nat.prod_primeFactors_pow_factorization hv.ne']
  apply Finset.prod_dvd_prod_of_dvd
  intro t _
  rw [←Nat.pow_mul]
  exact Nat.pow_dvd_pow _ (Nat.div_mul_le_self _ _)

def tieLimit (p x : Nat) := tieRoot (tieTotal x+1) (tieWeighted p x)

theorem tie_limit_all (hp : 1<p) (hx : 0<x) (hi : i∣x) (hl : (3*i)^8<x) :
    a (p*i)∣tieLimit p x*a x := by
  by_cases hh : a (p*i)∣a x
  · exact Nat.dvd_trans hh (Nat.dvd_mul_left ..)
  exact (residual_spec (positive (Nat.mul_pos (by omega : 0<p)
    (Nat.pos_of_dvd_of_pos hi hx)))).mp
    (tie_weighted_root (tie_at_pos (by omega) (Nat.pos_of_dvd_of_pos hi hx))
      (tie_weighted_positive hp _) (Nat.succ_pos _) (tie_weighted_cover hp hi hh hx hl))

theorem Prior.tie_limit_price (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 0<x) (hs : SmallFour (p*x)) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v)
    (hn : v<n) :
    (a x*tieLimit p x)^tieTotal x*tieLimit p x≤(a u*a v)^tieTotal x := by
  rw [Nat.mul_pow,Nat.mul_assoc,←Nat.pow_succ]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd
    (tie_weighted_positive hp.1.large x) (tie_root_charge
      (tie_weighted_positive hp.1.large x) _).2)) (h.tie_weighted_price hp hx hs hu hv hn)

end A211384Rounding
#print axioms A211384Rounding.tie_root_charge
#print axioms A211384Rounding.tie_limit_all
#print axioms A211384Rounding.Prior.tie_limit_price
