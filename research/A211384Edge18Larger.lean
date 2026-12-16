import A211384Low18Semi

/-!
# Two large cofactors and the five possible exceptions
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

variable (hc : A211384Six18.window 0 15000)
include hc

theorem enlarged (hl : FirstLow d) (he : ¬Earlier (2*d)) : Simultaneous 16 d := by
  rcases joint16 hl he with h|⟨q,hq,rfl⟩
  · exact h
  rw [show 2*(9*q)=18*q by omega] at he
  exact (he (A211384Low18.nine_descent hc hl hq)).elim

theorem joint121 (hl : FirstLow d) (he : ¬Earlier (2*d)) :
    Simultaneous 121 d ∨ ∃ q : ℕ, q.Prime ∧
      (d=16*q ∨ d=32*q ∨ d=49*q ∨ d=64*q ∨ d=81*q) := by
  have hn := hl.large
  rcases classify (H:=121) (by omega) (by omega) hl.composite with h|⟨p,h⟩
  · exact .inl h
  obtain ⟨u,v,hu,hv,hne,hu',hv'⟩ := enlarged hc hl he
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
  have hq₁ : 16≤d/q := by
    by_cases h : u=p
    · rwa [←hw v hv (by omega)]
    rwa [←hw u hu h]
  rw [hd,Nat.mul_div_cancel _ hq.pos] at hq₁
  by_cases hi : i=0
  · rw [hi,pow_one] at hq₁ hd hb
    subst d
    have := A211384Low18.semi127 hc hl hp hq (by omega) he
    omega
  have h₀ := Nat.pow_le_pow_right hp.pos (show 2≤ i+1 by omega)
  have h₁ : p≤10 := by
    by_contra! hx
    have := Nat.pow_le_pow_left (show 11≤p by omega) 2
    omega
  have h₂ : i≤5 := by
    by_contra! hx
    have h₄ := Nat.pow_le_pow_left hp₀ 7
    have := Nat.pow_le_pow_right hp.pos (show 7≤ i+1 by omega)
    omega
  have hp' : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
    exact (by decide : ∀ i : Fin 11, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7)
      ⟨p,by omega⟩ hp
  have hh : p^(i+1)=25 ∨ p^(i+1)=27 ∨ p^(i+1)=16 ∨ p^(i+1)=32 ∨
      p^(i+1)=49 ∨ p^(i+1)=64 ∨ p^(i+1)=81 := by
    rcases hp' with rfl|rfl|rfl|rfl <;> interval_cases i <;> omega
  rcases hh with h|h|h
  · rw [h] at hd
    subst d
    rw [show 2*(25*q)=50*q by omega] at he
    exact (he (twenty_five hc hl hq)).elim
  · rw [h] at hd
    subst d
    rw [show 2*(27*q)=54*q by omega] at he
    exact (he (twenty_seven hc hl hq)).elim
  refine .inr ⟨q,hq,?_⟩
  rcases h with h|h|h|h|h <;> rw [h] at hd <;> omega

end A211384Edge18
#print axioms A211384Edge18.enlarged
#print axioms A211384Edge18.joint121
