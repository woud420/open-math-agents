import A211384Track20Common

/-!
# Index restrictions for any unit step with a prime-power predecessor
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

theorem odd_excluded (hn : 5≤n) (ho : ¬2∣n)
    (hr : r.Prime) (hs : a (n-1)=r^k) : False := by
  have h₀ := even_three (show 2∣n-1 by omega)
  rw [hs] at h₀
  have h₁ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp (Nat.prime_three.dvd_of_dvd_pow h₀)
  have h₂ : ¬4∣n-1 := by
    intro h
    have h₃ := four_even h
    rw [hs,←h₁] at h₃
    exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h₃)
  obtain ⟨m,hm⟩ := (show 2∣n-1 by omega)
  obtain ⟨t,ht,hd⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have ht' : ¬2∣t := fun h => by have := h.trans hd;omega
  have h₃ := odd_prime_mod ht ht'
  have h₄ := term_dvd (hd.trans (show m∣n-1 by rw [hm];exact dvd_mul_left ..))
  rw [hs] at h₄
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hr).mp h₄
  have h₅ : i≠0 := by
    have := ht.two_le.trans (increasing.id_le t)
    intro h;rw [h,pow_zero] at hi;omega
  have h₆ : 3∣a t := by rw [hi,←h₁];exact dvd_pow_self _ h₅
  omega

end A211384Track20
#print axioms A211384Track20.odd_excluded
