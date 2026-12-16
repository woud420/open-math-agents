import A211384Low18Powers
import A211384Edge18Both

/-!
# Two sizeable prime deletions at the first loss below four
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Low18

theorem joint9 (hl : FirstLow d) (he : ¬Earlier (2*d)) : Simultaneous 9 d := by
  have h₀ : ∀ p ∈ d.primeFactors, 8≤d/p → 9≤d/p := by
    intro p hp hs
    by_contra! hh
    have hd := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    rw [show d/p=8 by omega,mul_comm] at hd
    rw [←hd] at hl
    exact first_eight (Nat.prime_of_mem_primeFactors hp) hl
  obtain ⟨p,q,hp,hq,hne,hu,hv⟩ := A211384Edge18.first_joint hl he
  exact ⟨p,q,hp,hq,hne,h₀ p hp hu,h₀ q hq hv⟩

theorem joint16 (hl : FirstLow d) (he : ¬Earlier (2*d)) :
    Simultaneous 16 d ∨ ∃ q : ℕ, q.Prime ∧ d=9*q := by
  have hn := hl.large
  rcases classify (H:=16) (by omega) (by omega) hl.composite with h|⟨p,h⟩
  · exact .inl h
  obtain ⟨u,v,hu,hv,hne,hu',hv'⟩ := joint9 hl he
  have hp := Nat.prime_of_mem_primeFactors h.1
  have hp₀ := hp.two_le
  rcases h.shape (by omega) with ⟨i,hi⟩|⟨i,q,hq,hqp,hd,hb⟩
  · cases i with
    | zero => exact (hl.composite (by rwa [hi,pow_one])).elim
    | succ i => exact (three_no_power hl.1 hl.2.1 hl.prev he hp i hi).elim
  have hw : ∀ w ∈ d.primeFactors, w≠p → w=q := by
    intro w hw hwp
    have hpw := Nat.prime_of_mem_primeFactors hw
    have hwd := Nat.dvd_of_mem_primeFactors hw
    rw [hd] at hwd
    rcases hpw.dvd_mul.mp hwd with h|h
    · exact (hwp ((Nat.prime_dvd_prime_iff_eq hpw hp).mp (hpw.dvd_of_dvd_pow h))).elim
    exact (Nat.prime_dvd_prime_iff_eq hpw hq).mp h
  have hq₁ : 9≤d/q := by
    by_cases h : u=p
    · rwa [←hw v hv (by omega)]
    rwa [←hw u hu h]
  rw [hd,Nat.mul_div_cancel _ hq.pos] at hq₁
  by_cases hi : i=0
  · rw [hi,pow_one] at hq₁ hd hb
    subst d
    have := three_semi hp hq (by omega) hl.1 hl.2.1 hl.prev he
    omega
  have h₀ := Nat.pow_le_pow_right hp.pos (show 2≤ i+1 by omega)
  have h₁ : p≤3 := by
    by_contra! hx
    have := Nat.pow_le_pow_left (show 4≤p by omega) 2
    omega
  have h₂ : i≤2 := by
    by_contra! hx
    have := Nat.pow_le_pow_left hp₀ 4
    have := Nat.pow_le_pow_right hp.pos (show 4≤ i+1 by omega)
    omega
  have h₃ : p^(i+1)=9 := by interval_cases i <;> interval_cases p <;> omega
  exact .inr ⟨q,hq,by rwa [h₃] at hd⟩

end A211384Edge18
#print axioms A211384Edge18.joint9
#print axioms A211384Edge18.joint16
