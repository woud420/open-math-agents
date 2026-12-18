import A211384Track21GcdPure

/-!
# Obstructions from the common divisors of terms at opposite cofactors
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {p q r z t k x y n : ℕ}
open A211384Reflect19
variable {l V B s c d : ℕ}

theorem aligned_coprime (h : Aligned n p q l V) (hx : x∣l) (hy : y∣l+1) :
    (a x).Coprime (a y) := by
  have ha := (Nat.gcd_dvd_left (a x) (a y)).trans ((term_dvd hx).trans h.quotients.2.2.2.2.2)
  have hb := (Nat.gcd_dvd_right (a x) (a y)).trans ((term_dvd hy).trans h.quotients.2.2.2.2.1)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right ha).mp hb)

theorem odd_power_divisor (x y : ℕ) : x+1∣x^(2*y+1)+1 := by
  induction y with
  | zero => simp
  | succ y ih =>
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_right ih x)).mp
    rw [show x^(2*y.succ+1)+1+x*(x^(2*y+1)+1)=(x+1)*(x*x^(2*y+1)+1) by
      rw [show 2*y.succ+1=2*y+1+2 by omega,pow_add];ring]
    exact dvd_mul_right ..

theorem aligned_odd_test (h : Aligned n p q l V) (hl : l=2^k)
    (hv : c≤k) (hy : y∣2^d+1) (hk : k=d*(2*z+1)) :
    (a (2^c)).Coprime (a y) := by
  apply aligned_coprime h (by rw [hl];exact pow_dvd_pow 2 hv)
  rw [hl,hk,pow_mul]
  exact hy.trans (odd_power_divisor ..)

theorem aligned_exponent (h : Aligned n p q l V) (hl : l=2^k) (hk : 3≤k) :
    4∣k := by
  have ho : 2∣k := by
    by_contra! hh
    exact (by decide : ¬(a (2^2)).Coprime (a 3))
      (aligned_odd_test h hl (by omega) (d:=1) (z:=k/2) (by decide) (by omega))
  by_contra! hh
  have h₁ : ¬(a (2^6)).Coprime (a 5) := by
    rw [←table_eq (2^6) (by decide) (by decide)]
    decide +kernel
  exact h₁ (aligned_odd_test h hl (by omega) (d:=2) (z:=k/4) (by decide) (by omega))

end A211384Track20
#print axioms A211384Track20.aligned_coprime
#print axioms A211384Track20.odd_power_divisor
#print axioms A211384Track20.aligned_odd_test
#print axioms A211384Track20.aligned_exponent
