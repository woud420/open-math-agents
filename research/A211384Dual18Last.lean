import A211384Dual18Next
import A211384Dual18Run

/-!
# Two prime deletions with cofactors at least 125 at the first low doubling

The special shapes for a quotient of three remain separate.
The new lower bound at two needs no absence of earlier failures.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem first_joint125 (hl : FirstLow d) (hv : mult 2 d=2) :
    TwoLoss 125 4 d := by
  have hn := hl.large
  have hf : A211384Jump17.Failure 2 8 4 d :=
    ⟨by omega,by omega,fun _ => before_low hl⟩
  apply hf.both (by decide)
  rcases classify (H:=125) (by omega) (by omega) hl.composite with h|⟨p,h⟩
  · exact h
  obtain ⟨u,v,hu,hv',hne,hu',hv'',_⟩ := (first_joint121 hl hv).1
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
  have hq₁ : 121≤d/q := by
    by_cases h : u=p
    · rwa [←hw v hv' (by omega)]
    rwa [←hw u hu h]
  rw [hd,Nat.mul_div_cancel _ hq.pos] at hq₁
  by_cases hi : i=0
  · rw [hi,pow_one] at hd hb
    subst d
    have := first_semiprime hl hp hq
    omega
  have h₀ := Nat.pow_le_pow_right hp.pos (show 2≤ i+1 by omega)
  have h₁ : p≤11 := by
    by_contra! hx
    have := Nat.pow_le_pow_left (show 12≤p by omega) 2
    omega
  have h₂ : i≤5 := by
    by_contra! hx
    have h₄ := Nat.pow_le_pow_left hp₀ 7
    have := Nat.pow_le_pow_right hp.pos (show 7≤ i+1 by omega)
    omega
  have hh : p^(i+1)=121 := by interval_cases i <;> interval_cases p <;> omega
  rw [hh] at hd
  subst d
  exact (first121 hl hq hv).elim

theorem first_alternatives (hd : 7≤d) (hv : mult 2 d=2) :
    ∃ i, 2500000< i ∧ i≤d ∧ FirstLow i ∧
      ((mult 2 i=2 ∧ a i=M i ∧ TwoLoss 125 4 i ∧
        ∀ p, 2≤p → p∣i → 2*p^2 < mult p (i/p)) ∨
       (i<d ∧ mult 2 i=3 ∧ (TwoLoss 121 4 i ∨ Special i))) := by
  have hn := low_double hd hv
  obtain ⟨i,hi,hl⟩ := first_below (show 155≤d by omega) (by omega)
  have hi₀ := hl.large
  refine ⟨i,hi₀,hi,hl,?_⟩
  by_cases hh : mult 2 i=2
  · exact .inl ⟨hh,first_exact hl hh,first_joint125 hl hh,fun _ => strict_divisor hl hh⟩
  have := hl.2.1
  have := mult_lower (by omega : 0< i) 2
  refine .inr ⟨?_,by omega,(genuine_joint hl).imp_right And.left⟩
  exact hi.lt_of_ne (by rintro rfl;contradiction)

end A211384Dual18
#print axioms A211384Dual18.first_joint125
#print axioms A211384Dual18.first_alternatives
