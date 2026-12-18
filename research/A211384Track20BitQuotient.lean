import A211384Track20BitFloor

/-!
# Quotients above even divisors of an index with a binary predecessor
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
theorem not_nine (hk : k.Prime) (hl : 3<k) : ¬9∣2^k+1 := by
  have h₀ : ¬3∣k := fun h => hl.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hk).mp h)
  have h : (2:ℕ)^k%9=2^(k%6)%9 := by
    calc
      _ = (2^(k%6)*(2^6)^(k/6))%9 := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ = _ := by
        rw [Nat.mul_mod, Nat.pow_mod (2^6), show (2:ℕ)^6%9=1 by decide,one_pow,
          show (1:ℕ)%9=1 by decide,mul_one,Nat.mod_mod]
  have := Nat.mod_lt k (by decide : 0<6)
  have h₁ : k%6≠3 := by omega
  interval_cases k%6 <;> norm_num at h <;> omega

theorem odd_part (hk : k.Prime) (ho : k%2=1) (hd : x∣2^k+1)
    (h₃ : ¬3∣x) : 2*k∣x-1 := by
  have h₀ : x.Coprime (2+1) := (Nat.prime_three.coprime_iff_not_dvd.mpr h₃).symm
  have h₁ := divisor_period hk ho (by decide : 0<2) hd h₀
  have h₂ : 2∣2^k := dvd_pow_self _ hk.ne_zero
  have h₄ : ¬2∣x := fun h => by have := h.trans hd;omega
  have h₅ := (Nat.modEq_iff_dvd' (show 1≤x by omega)).mp h₁.symm
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣k)).mul_dvd_of_dvd_of_dvd
    (by omega) h₅

theorem even_quotient (hu : Bad n) (hs : a (n-1)=2^k) (hk : k.Prime)
    (hx : 0<x) (he : 2∣x) (hm : 1< m) (hd : m*x∣n) :
    2*k∣mult m x-1 ∧ 2*k+1≤ mult m x := by
  have hn : 4≤n := by by_contra! h;exact bounded _ (by omega) hu
  have ho := (even_shape hn (he.trans ((dvd_mul_left ..).trans hd))
    hu.2.2.2.2 Nat.prime_two hs).2.1
  have h₀ := term_dvd hd
  rw [hu.2.2.2.2,hs,mult_eq] at h₀
  have h₁ : 3∣a x := term_dvd he
  have h₂ : ¬3∣mult m x := fun h => not_nine hk
    (by have := bit_floor hu hs;omega) ((Nat.mul_dvd_mul h h₁).trans h₀)
  have h₃ := odd_part hk ho ((dvd_mul_right ..).trans h₀) h₂
  have h₄ := mult_lower hx m
  have h₅ := Nat.le_of_dvd (by omega) h₃
  exact ⟨h₃,by omega⟩

end A211384Track20
#print axioms A211384Track20.not_nine
#print axioms A211384Track20.odd_part
#print axioms A211384Track20.even_quotient
