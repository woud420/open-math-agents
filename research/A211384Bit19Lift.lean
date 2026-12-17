import A211384Bit19Joint
import A211384Bit19OddTop

/-!
# Two large prime deletions or a binary exception
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem lift_pair (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1))
    (hh : Simultaneous 121 n) :
    Simultaneous 243 n ∨ ∃ q : ℕ, q.Prime ∧ n=128*q := by
  have hl := low_double (by omega) hv
  have hg := (drop_two hn hv hw).1
  have hc : ¬n.Prime := fun hp => no_power hn hg n 1 hp (pow_one _).symm
  rcases A211384Jump17.classify (H:=243) (by omega) (by omega) hc with h|⟨p,h⟩
  · exact .inl h
  obtain ⟨u,v,hu,hv',hne,hu',hv''⟩ := hh
  have hp := Nat.prime_of_mem_primeFactors h.1
  have hp₀ := hp.two_le
  rcases h.shape (by omega) with ⟨i,hi⟩|⟨i,q,hq,_,hd,hb⟩
  · exact (no_power hn hg p (i+1) hp hi).elim
  have hpq : ∀ w ∈ n.primeFactors, w≠p → w=q := by
    intro w hw hwp
    have hpw := Nat.prime_of_mem_primeFactors hw
    have hwd := Nat.dvd_of_mem_primeFactors hw
    rw [hd] at hwd
    rcases hpw.dvd_mul.mp hwd with h|h
    · exact (hwp ((Nat.prime_dvd_prime_iff_eq hpw hp).mp (hpw.dvd_of_dvd_pow h))).elim
    exact (Nat.prime_dvd_prime_iff_eq hpw hq).mp h
  have hq₁ : 121≤n/q := by
    by_cases h : u=p
    · rwa [←hpq v hv' (by omega)]
    rwa [←hpq u hu h]
  rw [hd,Nat.mul_div_cancel _ hq.pos] at hq₁
  by_cases hi : i=0
  · rw [hi,pow_one] at hd
    exact (no_semiprime hn hv hw hp hq hd).elim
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
  have hs : p^(i+1)=121 ∨ p^(i+1)=125 ∨ p^(i+1)=128 ∨ p^(i+1)=169 := by
    have ht : ∀ p : Fin 16, ∀ i : Fin 7, p.val.Prime →
        121≤p.val^(i.val+1) → p.val^(i.val+1)<243 →
        p.val^(i.val+1)=121 ∨ p.val^(i.val+1)=125 ∨ p.val^(i.val+1)=128 ∨
        p.val^(i.val+1)=169 := by decide
    exact ht ⟨p,by omega⟩ ⟨i,by omega⟩ hp hq₁ hb
  rcases hs with hs|hs|hs|hs <;> rw [hs] at hd <;> subst n
  · exact (no121 hq hv hw).elim
  · exact (no125 hq hv hw).elim
  · exact .inr ⟨q,hq,rfl⟩
  exact (no169 hq hv hw).elim

end A211384Bit19
#print axioms A211384Bit19.lift_pair
