import A211384Odd21Core
import A211384GreedyMixedJump

namespace A211384Odd21
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Tri
set_option maxHeartbeats 80000000 in
theorem floor16 (he : ¬Decrease n) (hx : 2237≤x) (hl : 2*x<n) :
    2^16≤ mult 2 x := by
  by_cases hu : x≤11999
  · have h : 65535*a x < a (2*x) := sampleCover_sound (δ:=0)
      (xs:=[2435,2537,2651,2705,2771,2939,3497,4259,5459,6449,9407,11999])
      (by decide +kernel) hx hu
    rw [mult_eq] at h
    exact Nat.lt_of_mul_lt_mul_right h
  exact (show 2^16≤2^36 by decide).trans (high_double he (by omega) hl)

theorem prime_large (he : ¬Decrease n) (hx : 2237≤x) (ho : ¬2∣x)
    (hp : p.Prime) (hp' : 3≤p) (hl : x*p≤n) :
    2^14 * a x * a p < a (x*p) := by
  have h₀ := Nat.mul_lt_mul_of_pos_right (show 2<p by omega) (show 0<x by omega)
  rw [mul_comm p x] at h₀
  have h₁ := prime_gain he (by omega) ho hp hp' hl
  rw [mult_eq 2 x] at h₁
  have h₂ := Nat.mul_le_mul_right (a p) (Nat.mul_le_mul_right (a x)
    (floor16 he hx (h₀.trans_le hl)))
  rw [show 2^16=4*2^14 by decide,mul_assoc 4,mul_assoc 4] at h₂
  exact Nat.lt_of_mul_lt_mul_left (h₂.trans_lt h₁)

theorem large_cofactor (hu : Bad n) : 2237≤ n/n.minFac := by
  have h₀ : 5000000<n := Nat.lt_of_not_ge fun h => A211384GreedyTable.Fifth.bounded _ h hu
  have h₁ := Nat.minFac_le_div (by omega : 0<n) hu.2.1
  by_contra! h
  have h₂ := Nat.mul_le_mul (h₁.trans (show n/n.minFac≤2236 by omega))
    (show n/n.minFac≤2236 by omega)
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd n)] at h₂
  omega

theorem bad_gain (hu : Bad n) (ho : ¬2∣n) (he : ¬Decrease n) :
    2^14 * a (n/n.minFac) * a n.minFac < a n := by
  have hp := Nat.minFac_prime (show n≠1 by have := hu.1;omega)
  have hm := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have ho₀ : ¬2∣n/n.minFac := fun h => ho ((dvd_mul_of_dvd_left h n.minFac).trans (dvd_of_eq hm))
  have ho₁ : 3≤n.minFac := by
    have h₀ : n.minFac≠2 := fun h => ho (h ▸ Nat.minFac_dvd n)
    have := hp.two_le
    omega
  have h := prime_large he (large_cofactor hu) ho₀ hp ho₁ hm.le
  rwa [hm] at h

theorem tight_decrease (hu : Tight n) : Decrease n := by
  have ho : ¬2∣n := fun h => (by have := (hu.prime Nat.prime_two h).1;omega)
  by_contra he
  have h := bad_gain hu.bad ho he
  have hm := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have ht := hu.mul (dvd_of_eq hm)
  rw [hm] at ht
  rw [ht,mul_assoc] at h
  omega

end A211384Odd21
#print axioms A211384Odd21.floor16
#print axioms A211384Odd21.prime_large
#print axioms A211384Odd21.bad_gain
#print axioms A211384Odd21.tight_decrease
