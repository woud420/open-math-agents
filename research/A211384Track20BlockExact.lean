import A211384Track20BlockGcd

/-!
# The exact common factor for an arbitrary number of terms
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {e j : ℕ}

theorem reduce_gcd (hr : 1<r) (hj : j%2=1) (he : 0<e) (t : ℕ) :
    (r^j+1).gcd (series (r^e) t) =
      (r^(j.gcd (e*t))+1).gcd (series (r^e) t) := by
  have hr₀ : 0<r := by omega
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right ..)
    rw [Nat.gcd_comm j]
    apply minus_plus hr₀ hj _ (Nat.gcd_dvd_left ..)
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one r (dvd_mul_left (e*t) 2))
    rw [pow_mul,←geom_sum_mul_of_one_le (one_lt_pow₀ hr he.ne').le]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  have h := lift_plus hr₀ hj (dvd_refl (2*j.gcd (e*t))) (Nat.gcd_dvd_left j (e*t))
  exact Nat.gcd_dvd_gcd_of_dvd_left _ h.1

theorem block_gcd (hr : 1<r) (hj : j%2=1) (he : 0<e) (ho : 2∣e) (t : ℕ) :
    let u := j.gcd (e*t)
    let g := u.gcd e
    (r^g+1)*((r^j+1).gcd (series (r^e) t)) =
      (r^u+1)*((r^g+1).gcd (t/(u/g))) := by
  intro u g
  have hu : u%2=1 := by
    have h : ¬2∣u := fun h => by have := h.trans (Nat.gcd_dvd_left j (e*t));omega
    omega
  rw [reduce_gcd hr hj he]
  exact scaled_gcd hr hu he ho (Nat.gcd_dvd_right ..)

end A211384Track20
#print axioms A211384Track20.reduce_gcd
#print axioms A211384Track20.block_gcd
