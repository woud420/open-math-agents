import A211384Track20Unpaired
import A211384Odd22Pair

/-!
# A predecessor bound from the least prime factor alone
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
variable {e : ℕ}

theorem greatest (hm : 3≤ m) (hr : r.Prime) (hx : a m=r^k) :
    M m=a (m/m.minFac) := by
  have hp := Nat.minFac_prime (by omega : m≠1)
  have hy := Nat.div_dvd_of_dvd (Nat.minFac_dvd m)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp (show a (m/m.minFac)∣r^k by
    rw [←hx];exact term_dvd hy)
  refine Nat.dvd_antisymm (A211384Drop.from_cofactors (by omega) ?_)
    (Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨hy,Nat.div_lt_self (by omega) hp.one_lt⟩))
  intro p h
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp h
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp (show a (m/p)∣r^k by
    rw [←hx];exact term_dvd (Nat.div_dvd_of_dvd hd))
  have hh := increasing.monotone (Nat.div_le_div_left (Nat.minFac_le_of_dvd hp'.two_le hd)
    hp.pos (a:=m))
  rw [hi,hj] at hh ⊢
  exact Nat.pow_dvd_pow r ((Nat.pow_le_pow_iff_right hr.one_lt).mp hh)

theorem prime_cost (hp : p.Prime) (hp₀ : 3≤p) (hx : 0<x)
    (hr : r.Prime) (hs : a (p*x)=r^k) :
    a p≤ mult p x ∧ a p∣mult p x := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp (show a x∣r^k by
    rw [←hs];exact term_dvd (dvd_mul_left ..))
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp (show a p∣r^k by
    rw [←hs];exact term_dvd (dvd_mul_right ..))
  have hu := OMA.A211384.prime_increment p hp₀ hp
  have hj' : j≠0 := by
    have := hp₀.trans (increasing.id_le p)
    intro h;rw [h,pow_zero] at hj;omega
  have hc : (a x).Coprime (a (p-1)) := by
    rw [hi]
    apply Nat.Coprime.pow_left
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    have h' : r∣a (p-1)+1 := by rw [←hu,hj];exact dvd_pow_self _ hj'
    exact hr.not_dvd_one ((Nat.dvd_add_right h).mp h')
  have h₀ := Nat.le_of_dvd (pos _ (Nat.mul_pos (by omega : 0<p-1) hx))
    (hc.symm.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  have h₁ := h₀.trans_lt (increasing (Nat.mul_lt_mul_of_pos_right (by omega : p-1<p) hx))
  rw [mult_eq p x] at h₁
  have h₂ : a p≤ mult p x := by have := Nat.lt_of_mul_lt_mul_right h₁;omega
  refine ⟨h₂,(Nat.mul_dvd_mul_iff_right (pos _ hx)).mp ?_⟩
  have h₃ := Nat.mul_le_mul_right (a x) h₂
  rw [←mult_eq,hs,hi,hj,←pow_add] at h₃ ⊢
  exact Nat.pow_dvd_pow r ((Nat.pow_le_pow_iff_right hr.one_lt).mp h₃)

end A211384Track20
#print axioms A211384Track20.greatest
#print axioms A211384Track20.prime_cost
