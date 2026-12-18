import A211384Bit19Routes

/-!
# Cancelling the same two cofactor quotients before and after doubling
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem swap_missing (hu : 0<u) (hv : 0<v) (hx : 0<x) (hy : 0<y)
    (he : u*x=v*y) : missing u v=missing y x := by
  have h (z : ℕ) : missing u v∣z ↔ missing y x∣z := by
    rw [←lift_iff hu,←lift_iff hy,←Nat.mul_dvd_mul_iff_right hx,he,
      show v*z*x=v*(x*z) by ac_rfl,Nat.mul_dvd_mul_iff_left hv]
  exact Nat.dvd_antisymm ((h _).mpr (dvd_refl _)) ((h _).mp (dvd_refl _))

theorem at_row (hp : p∈d.primeFactors) (_ht : 0<t) :
    mult p (t*(d/p))*a (t*(d/p))=a (t*d) := by
  rw [←mult_eq,mul_left_comm,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]

theorem swap_row (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) (ht : 0<t) :
    missing (mult p (t*(d/p))) (mult q (t*(d/q))) =
      missing (a (t*(d/q))) (a (t*(d/p))) := by
  have hx := Nat.mul_pos ht (row_pos hp)
  have hy := Nat.mul_pos ht (row_pos hq)
  exact swap_missing ((Nat.prime_of_mem_primeFactors hp).pos.trans_le (mult_lower hx _))
    ((Nat.prime_of_mem_primeFactors hq).pos.trans_le (mult_lower hy _)) (pos _ hx) (pos _ hy)
    ((at_row hp ht).trans (at_row hq ht).symm)

def shared (d p q : ℕ) : ℕ :=
  (missing (mult p (d/p)) (mult q (d/q))).gcd
    (missing (mult p (2*(d/p))) (mult q (2*(d/q))))

def across (d p : ℕ) : ℕ := d.primeFactors.lcm (shared d p)

theorem shared_dvd (hp : p∈d.primeFactors) (hq : q∈d.primeFactors) :
    missing (a (d/q)) (a (2*(d/p))) ∣ shared d p q := by
  have hy := pos _ (row_pos hq)
  have hy' := pos _ (Nat.mul_pos (by decide : 0<2) (row_pos hq))
  have h₁ := swap_row hp hq (by decide : 0<1)
  simp only [one_mul] at h₁
  rw [shared,h₁,swap_row hp hq (by decide)]
  apply Nat.dvd_gcd
  · apply (lift_iff hy).mp
    exact dvd_trans ((lift_iff hy).mpr (dvd_refl _))
      (Nat.mul_dvd_mul_right (term_dvd (dvd_mul_left ..)) _)
  apply (lift_iff hy).mp
  exact dvd_trans (term_dvd (dvd_mul_left ..)) ((lift_iff hy').mpr (dvd_refl _))

theorem shared_upper (d p : ℕ) :
    across d p ∣ Nat.gcd (mult p (d/p)) (mult p (2*(d/p))) := by
  apply Finset.lcm_dvd
  intro q _
  unfold shared missing
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))
    ((Nat.gcd_dvd_right ..).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))

end A211384Bit19
#print axioms A211384Bit19.swap_row
#print axioms A211384Bit19.shared_dvd
#print axioms A211384Bit19.shared_upper
