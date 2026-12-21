import A211384Track22FiniteOrbitThreeRetain
import A211384Track22OrbitThreeTake

/-!
# The lcm squared suffices after the middle exponent is cancelled
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitMedian (i j k : Nat) :=
  Nat.lcm (Nat.gcd i j) (Nat.lcm (Nat.gcd i k) (Nat.gcd j k))

def orbitRange (i j k : Nat) :=
  Nat.lcm i (Nat.lcm j k)

theorem orbit_median_bound (hi : 0< i) (hj : 0<j) (hk : 0<k) :
    i*j*k≤orbitRange i j k^2*orbitMedian i j k := by
  have ha := Nat.lcm_pos hj hk
  have hb := Nat.lcm_pos hi ha
  have hc := Nat.gcd_pos_of_pos_left j hi
  have hd := Nat.gcd_pos_of_pos_left k hi
  have he := Nat.gcd_pos_of_pos_left k hj
  have hf := Nat.lcm_pos hd he
  have hg := Nat.lcm_pos hc hf
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos hb) hg)
  apply (Nat.factorization_le_iff_dvd (Nat.mul_pos (Nat.mul_pos hi hj) hk).ne'
    (Nat.mul_pos (Nat.pow_pos hb) hg).ne').mp
  intro t
  rw [joint_value_mul (Nat.mul_pos hi hj) hk,joint_value_mul hi hj,
    joint_value_mul (Nat.pow_pos hb) hg,joint_value_pow,
    Nat.factorization_lcm hi.ne' ha.ne',Nat.factorization_lcm hj.ne' hk.ne',
    Nat.factorization_lcm hc.ne' hf.ne',Nat.factorization_lcm hd.ne' he.ne',
    Nat.factorization_gcd hi.ne' hj.ne',Nat.factorization_gcd hi.ne' hk.ne',
    Nat.factorization_gcd hj.ne' hk.ne']
  simp only [Finsupp.sup_apply,Finsupp.inf_apply]
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_median_bound
