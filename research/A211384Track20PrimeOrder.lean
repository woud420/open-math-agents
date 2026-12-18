import A211384Track20Fermat

/-!
# Prime exponents force common divisors of all predecessor terms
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
theorem prime_successor (hn : 4≤n) (ho : 2∣n) (hu : a n=a (n-1)+1)
    (hs : a (n-1)=2^k) (hk : k.Prime) (hq : q.Prime)
    (hd : q∣n) (hq' : q≠2) :
    k∣a (q-1) ∧ 3*k∣a (q-1) := by
  have h₀ := (even_shape hn ho hu Nat.prime_two hs).2.1
  have h₁ := term_dvd hd
  rw [hu,hs] at h₁
  have h₂ := odd_prime_mod hq (by
    intro h
    exact hq' ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm)
  have h₃ : (a q).Coprime (2+1) := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have h₄ := divisor_period hk h₀ (by decide : 0<2) h₁ h₃
  have h₅ := (Nat.modEq_iff_dvd' (pos q hq.pos : 1≤a q)).mp h₄.symm
  have h₆ : 3≤q := by have := hq.two_le;omega
  rw [OMA.A211384.prime_increment q h₆ hq,Nat.add_sub_cancel] at h₅
  have h₇ := OMA.A211384.prime_increment q h₆ hq
  have hk₀ : k≠3 := by
    intro he
    rw [he] at hs
    have : n-1≤a (n-1) := increasing.id_le _
    have h₈ : n≤9 := by omega
    have h₉ : a (n-1)≠8 := by
      interval_cases n <;> decide +kernel
    exact h₉ hs
  have h₈ := (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣k by
    intro h
    exact hk₀ ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hk).mp h).symm))
  have h₉ := h₈.mul_dvd_of_dvd_of_dvd (show 3∣a (q-1) by omega) h₅
  exact ⟨h₅,h₉⟩

end A211384Track20
#print axioms A211384Track20.prime_successor
