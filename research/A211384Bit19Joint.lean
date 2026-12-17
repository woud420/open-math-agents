import A211384Bit19Falls

/-!
# Two large prime deletions at arbitrary drops to two
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem no_semiprime (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1))
    (hp : p.Prime) (hq : q.Prime) : n≠p*q := by
  intro he
  have h := (drop_two hn hv hw).2.2.2 p q hp hq he
  rw [he] at h
  rcases Nat.prime_two.dvd_mul.mp h with h|h
  · rw [←(Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h] at he
    subst n
    exact binary four hq (by decide : 0≤4) (by simpa using hn) (by simpa using hv) (by simpa using hw)
  rw [←(Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h,mul_comm] at he
  subst n
  exact binary four hp (by decide : 0≤4) (by simpa using hn) (by simpa using hv) (by simpa using hw)

theorem possible (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1)) :
    Simultaneous 121 n ∨ ∃ q : ℕ, q.Prime ∧ (n=64*q ∨ n=81*q) := by
  have hl := low_double (by omega) hv
  have hg := (drop_two hn hv hw).1
  have hc : ¬n.Prime := fun hp => no_power hn hg n 1 hp (pow_one _).symm
  rcases A211384Jump17.classify (H:=121) (by omega) (by omega) hc with h|⟨p,h⟩
  · exact .inl h
  have hp := Nat.prime_of_mem_primeFactors h.1
  have hp₀ := hp.two_le
  rcases h.shape (by omega) with ⟨i,hi⟩|⟨i,q,hq,_,hd,hb⟩
  · exact (no_power hn hg p (i+1) hp hi).elim
  by_cases hi : i=0
  · rw [hi,pow_one] at hd
    exact (no_semiprime hn hv hw hp hq hd).elim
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
  by_cases he : p=2
  · subst p
    by_cases hk : i≤4
    · rw [pow_succ',mul_assoc] at hd
      subst n
      exact (binary four hq hk hn hv hw).elim
    exact .inr ⟨q,hq,.inl (by rw [show i=5 by omega] at hd;exact hd)⟩
  have hp' : p=3 ∨ p=5 ∨ p=7 := by
    have := (by decide : ∀ i : Fin 11, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7)
      ⟨p,by omega⟩ hp
    exact this.resolve_left he
  have hh : p^(i+1)=9 ∨ p^(i+1)=25 ∨ p^(i+1)=27 ∨ p^(i+1)=49 ∨ p^(i+1)=81 := by
    rcases hp' with rfl|rfl|rfl <;> interval_cases i <;> omega
  rcases hh with h|h|h|h|h <;> rw [h] at hd <;> subst n
  · exact (hw.ne' (nine_fall hq (.inl rfl) hv).1).elim
  · exact (no25 hq hv hw).elim
  · exact (hw.ne' (nine_fall hq (.inr rfl) hv).1).elim
  · exact (no49 hq hv hw).elim
  exact .inr ⟨q,hq,.inr rfl⟩

theorem joint (hs : Six) (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1)) :
    Simultaneous 121 n ∨ ∃ q : ℕ, q.Prime ∧ n=64*q ∧
      M n=14*a (32*q) ∧ a n=28*a (32*q) ∧ mult 2 (n-1)=3 ∧
      9∣mult q 32 ∧ (mult q 32).Coprime 14 := by
  rcases possible hn hv hw with h|⟨q,hq,rfl|rfl⟩
  · exact .inl h
  · exact .inr ⟨q,hq,rfl,at64 four hq hv hw⟩
  exact (no81 hs hq hv hw).elim

end A211384Bit19
#print axioms A211384Bit19.no_semiprime
#print axioms A211384Bit19.possible
#print axioms A211384Bit19.joint
