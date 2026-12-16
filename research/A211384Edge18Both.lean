import A211384Edge18Supply

/-!
# Joint losses beyond the isolated binary cases
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Universal.Budget

theorem binary64_low (hl : FirstLow (64*q)) (hq : q.Prime)
    (hv : mult 2 (64*q)=2) : Earlier (128*q) := by
  by_contra he
  have hn := hl.large
  have hw := hl.prev
  have hc := cover_pow_prime hq 5
  rw [show mult 2 (2^5)=14 by decide +kernel,show 2^5=32 by decide] at hc
  rw [show 64*q=2*(32*q) by omega] at hl hv hw
  have hg : mult 2 (32*q)∣14 := by
    rcases hc.ratio (by omega) hv (by omega) with ⟨_,hd⟩|⟨_,h,_⟩
    · exact hd
    omega
  have h₀ := Nat.le_of_dvd (by decide : 0<14) hg
  have h₁ : 28*a (32*q)<a (4*(32*q)) := by
    rcases le_total (32*q) (2^128) with h|h
    · have := forty_three (by omega) h
      have := pos (32*q) (by omega)
      omega
    exact A211384Low18.first_gap h hl (progression _ h)
  rw [show 4*(32*q)=2*(2*(32*q)) by omega,mult_eq 2 (2*(32*q)),hv,
    mult_eq 2 (32*q)] at h₁
  have := Nat.mul_le_mul_right (a (32*q)) h₀
  omega

theorem joint64 (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1))
    (he : ¬Earlier (2*n)) : Simultaneous 64 n := by
  rcases joint_near hn hv hw he with ⟨p,q,hp,hq,hne,hu,hw⟩|⟨q,hq,rfl|rfl⟩
  · exact ⟨p,q,hp,hq,hne,by omega,by omega⟩
  · exact (he (by rw [show 2*(32*q)=64*q by omega];exact binary32_descent hq hv hw)).elim
  have := low_double (by omega) hv
  have hq₀ : 64≤q := by omega
  have h₂ : 0<64*q := by omega
  refine ⟨2,q,Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by omega,h₂.ne'⟩,
    Nat.mem_primeFactors.mpr ⟨hq,dvd_mul_left ..,h₂.ne'⟩,by omega,by omega,?_⟩
  rw [Nat.mul_div_cancel _ hq.pos]

theorem joint81 (hl : FirstLow d) (hv : mult 2 d=2)
    (he : ¬Earlier (2*d)) : Simultaneous 81 d := by
  have hn := hl.large
  have hw := hl.prev
  rcases joint_near (by omega) hv (by omega) he with h|⟨q,hq,rfl|rfl⟩
  · exact h
  · exact (he (by rw [show 2*(32*q)=64*q by omega];exact binary32_descent hq hv (by omega))).elim
  exact (he (by rw [show 2*(64*q)=128*q by omega];exact binary64_low hl hq hv)).elim

end A211384Edge18
#print axioms A211384Edge18.binary64_low
#print axioms A211384Edge18.joint64
#print axioms A211384Edge18.joint81
