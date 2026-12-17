import A211384Edge18Composite

/-!
# Two large prime deletions at a first quotient of two
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Dual18

theorem two243 (hl : FirstLow d) (hv : mult 2 d=2) :
    TwoLoss 243 4 d := by
  have hn := hl.large
  have hf : A211384Jump17.Failure 2 8 4 d :=
    ⟨by omega,by omega,fun _ => before_low hl⟩
  apply hf.both (by decide)
  rcases classify (H:=243) (by omega) (by omega) hl.composite with h|⟨p,h⟩
  · exact h
  obtain ⟨u,v,hu,hv',hne,hu',hv'',_⟩ := first_joint125 hl hv
  have hp := Nat.prime_of_mem_primeFactors h.1
  have hp₀ := hp.two_le
  rcases h.shape (by omega) with ⟨i,hi⟩|⟨i,q,hq,_,hd,hb⟩
  · cases i with
    | zero => exact (hl.composite (by rwa [hi,pow_one])).elim
    | succ i => exact (first_no_power hl hp i hi).elim
  have hw : ∀ w ∈ d.primeFactors, w≠p → w=q := by
    intro w hw hwp
    have hpw := Nat.prime_of_mem_primeFactors hw
    have hwd := Nat.dvd_of_mem_primeFactors hw
    rw [hd] at hwd
    rcases hpw.dvd_mul.mp hwd with h|h
    · exact (hwp ((Nat.prime_dvd_prime_iff_eq hpw hp).mp (hpw.dvd_of_dvd_pow h))).elim
    exact (Nat.prime_dvd_prime_iff_eq hpw hq).mp h
  have hq₁ : 125≤d/q := by
    by_cases h : u=p
    · rwa [←hw v hv' (by omega)]
    rwa [←hw u hu h]
  rw [hd,Nat.mul_div_cancel _ hq.pos] at hq₁
  by_cases hi : i=0
  · rw [hi,pow_one] at hd hb
    subst d
    exact (no_semi hl hv hp hq).elim
  have h₀ := Nat.pow_le_pow_right hp.pos (show 2≤ i+1 by omega)
  have h₁ : p≤15 := by
    by_contra! hx
    have := Nat.pow_le_pow_left (show 16≤p by omega) 2
    omega
  have h₂ : i≤6 := by
    by_contra! hx
    have h₄ := Nat.pow_le_pow_left hp₀ 8
    have := Nat.pow_le_pow_right hp.pos (show 8≤ i+1 by omega)
    omega
  have hs : p^(i+1)=125 ∨ p^(i+1)=128 ∨ p^(i+1)=169 := by
    have ht : ∀ p : Fin 16, ∀ i : Fin 7, p.val.Prime →
        125≤p.val^(i.val+1) → p.val^(i.val+1)<243 →
        p.val^(i.val+1)=125 ∨ p.val^(i.val+1)=128 ∨ p.val^(i.val+1)=169 := by decide
    exact ht ⟨p,by omega⟩ ⟨i,by omega⟩ hp hq₁ hb
  rcases hs with hs|hs|hs <;> rw [hs] at hd <;> subst d
  · exact (first125 hl hq hv).elim
  · exact (first128 hl hq hv).elim
  exact (first169 hl hq hv).elim

end A211384Edge18
#print axioms A211384Edge18.two243
