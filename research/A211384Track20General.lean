import A211384Track20OddPower

/-!
# At every even unit step the prime terms below a prime-power predecessor are squares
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
variable {j e : ℕ}

theorem divisor_even (hr : r.Prime) (ho : ¬2∣m) (hx : a m=r^k)
    (hm : a m%3=2) (ht : t.Prime) (hd : t∣m) :
    ∃ i, 0< i ∧ 2*i<k ∧ a t=r^(2*i) := by
  obtain ⟨b,hb⟩ := mod_power hm hx
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hr).mp (show a t∣r^k by rw [←hx];exact term_dvd hd)
  have hz : 0<j := by
    by_contra! hh
    rw [show j=0 by omega,pow_zero] at he
    have := ht.two_le.trans (increasing.id_le t)
    omega
  have he' : 2∣j := by
    by_contra hh
    have h₀ := odd_prime_mod ht (fun h => ho (h.trans hd))
    obtain ⟨u,hu⟩ := (show 2∣j-1 by omega)
    rw [he,show j=2*u+1 by omega,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,
      show r^2%3=1 by rw [Nat.pow_mod,b],one_pow,b] at h₀
    omega
  obtain ⟨i,hi⟩ := he'
  exact ⟨i,by omega,by omega,by rw [he,hi]⟩

theorem even_shape (hn : 4≤n) (ho : 2∣n) (hu : a n=a (n-1)+1)
    (hr : r.Prime) (hs : a (n-1)=r^k) :
    r%3=2 ∧ k%2=1 ∧ 3≤k ∧ ¬(n-1).Prime ∧
    ∀ t, t.Prime → t∣n-1 → ∃ i, 0< i ∧ 2*i<k ∧ a t=r^(2*i) := by
  have h₀ := even_three ho
  have h₁ : a (n-1)%3=2 := by omega
  obtain ⟨h₂,h₃⟩ := mod_power h₁ hs
  have h₄ (t : ℕ) := divisor_even (t:=t) hr (by omega : ¬2∣n-1) hs h₁
  have h₅ := Nat.minFac_prime (by omega : n-1≠1)
  obtain ⟨i,hi,hi',_⟩ := h₄ _ h₅ (Nat.minFac_dvd _)
  refine ⟨h₂,h₃,by omega,?_,h₄⟩
  intro hp
  have := odd_prime_mod hp (by omega)
  omega

end A211384Track20
#print axioms A211384Track20.divisor_even
#print axioms A211384Track20.even_shape
