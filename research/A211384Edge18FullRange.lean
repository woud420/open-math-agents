import A211384Edge18Repeated

/-!
# Remove the cofactor cutoff from the iterated relative descent test
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem small_base : 28^5*a 200<a 4000 := by
  have hs (j : ℕ) (hj : 500≤j) (hu : j≤2000) : 256*a j ≤ a (2*j) := by
    rw [mult_eq]
    exact Nat.mul_le_mul_right _ (seed_two hj (by omega))
  have h₀ := prime_floor
  have h₁ := hs 500 (by decide) (by decide)
  have h₂ := hs 1000 (by decide) (by decide)
  have h₃ := hs 2000 (by decide) (by decide)
  change 256*a 500≤a 1000 at h₁
  change 256*a 1000≤a 2000 at h₂
  change 256*a 2000≤a 4000 at h₃
  have h₄ : a 200≤2^21 := by
    rw [←table_eq _ (by decide) (by decide)]
    decide +kernel
  omega

theorem full_four (hy : 2≤y) (ho : 4^i*y≤x) (hi : 0< i)
    (hs : 300≤y ∨ 8000≤x) (he : ¬Earlier (2*x)) :
    28^i*a (2*y)<a (2*x) := by
  by_cases hh : 100≤y
  · exact repeated_four hh ho hi he
  have hu := (Nat.mul_le_mul_left (28^5) (increasing.monotone
    (by omega : 2*y≤200))).trans_lt small_base
  by_cases ht : i≤5
  · exact ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<28) ht)).trans_lt hu).trans_le
      (increasing.monotone (by omega))
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 5≤ i by omega)
  have hj' : 0<j := by omega
  rw [hj,add_comm,pow_add,mul_assoc] at ho
  rw [hj,add_comm,pow_add,mul_assoc]
  have hr : 2000 ≤ 4^5*y := by omega
  have hv := repeated_four (by decide : 100≤2000)
    ((Nat.mul_le_mul_left (4^j) hr).trans ho) hj' he
  rw [show 2*2000=4000 by decide] at hv
  exact (Nat.mul_le_mul_left (28^j) hu.le).trans_lt hv

theorem full_descent (hd : 2500000<d) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (hi : 0< i) (ho : 4^i*p≤q)
    (hb : mult q (d/q)*mult 2 (d/p) ≤ 28^i*(mult p (d/p)*mult 2 (d/q))) :
    ∃ n, 5000000<n ∧ n<2*(d/p) ∧ n<d ∧ Bad n := by
  have h₀ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  have h₂ : 4^i*(d/q)≤d/p := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.prime_of_mem_primeFactors hp).pos
    rw [h₀,mul_left_comm,←mul_assoc]
    exact (Nat.mul_le_mul_right _ ho).trans_eq h₁
  have hh : mult p (d/p)*a (d/p)=mult q (d/q)*a (d/q) := by
    rw [←mult_eq,←mult_eq,h₀,h₁]
  have hx := (Nat.prime_of_mem_primeFactors hp).pos.trans_le (mult_lower (row_pos hp) p)
  have he : Earlier (2*(d/p)) := by
    by_contra h
    have hp₀ := (Nat.prime_of_mem_primeFactors hp).two_le
    have h₄ := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤ i from hi)
    have h₅ := (Nat.mul_le_mul_right p h₄).trans ho
    have h₆ := pair_size hd hp hq (by omega)
    obtain ⟨hp',hp₁,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hq',hq₁,_⟩ := Nat.mem_primeFactors.mp hq
    have h₇ := ((Nat.coprime_primes hp' hq').mpr (by omega)).mul_dvd_of_dvd_of_dvd hp₁ hq₁
    rw [mul_comm] at h₇
    have h₈ := Nat.le_of_dvd (row_pos hq) ((Nat.dvd_div_iff_mul_dvd hq₁).mpr h₇)
    have h₃ := full_four (hp₀.trans h₈) h₂ hi h₆ h
    rw [mult_eq 2 (d/q),mult_eq 2 (d/p)] at h₃
    apply hb.not_gt
    apply Nat.lt_of_mul_lt_mul_right (a:=a (d/q))
    calc
      _ = mult p (d/p)*(28^i*(mult 2 (d/q)*a (d/q))) := by ring
      _ < mult p (d/p)*(mult 2 (d/p)*a (d/p)) := Nat.mul_lt_mul_of_pos_left h₃ hx
      _ = mult 2 (d/p)*(mult p (d/p)*a (d/p)) := by rw [mul_left_comm]
      _ = _ := by rw [hh]; ring
  obtain ⟨n,hn,hn'⟩ := he
  have h₃ := Nat.mul_le_mul_right (d/p) (Nat.prime_of_mem_primeFactors hp).two_le
  rw [h₀] at h₃
  exact ⟨n,lt_of_not_ge (fun h => bounded n h hn'),hn,hn.trans_le h₃,hn'⟩

end A211384Edge18
#print axioms A211384Edge18.small_base
#print axioms A211384Edge18.full_four
#print axioms A211384Edge18.full_descent
