import A211384Jump17Four
import A211384ShortDescent
import A211384ShortBinaryTwo

/-!
# First loss to two on two large complementary factors
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

private theorem odd_options (hp : p.Prime) (hp' : p≠2) (hi : 0< i) (hl : p^(i+1)<81) :
    p^(i+1)=9 ∨ p^(i+1)=25 ∨ p^(i+1)=27 ∨ p^(i+1)=49 := by
  have hp₀ := hp.two_le
  have h₁ := Nat.pow_le_pow_right hp.pos (show 2≤ i+1 by omega)
  have h₂ : p<9 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have h₃ : i≤2 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 3≤p by omega) 4
    have := Nat.pow_le_pow_right hp.pos (show 4≤ i+1 by omega)
    omega
  have h₄ : p=3 ∨ p=5 ∨ p=7 := by have := hp.eq_two_or_odd;omega
  rcases h₄ with rfl|rfl|rfl <;> interval_cases i <;> omega

theorem joint_odd (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1))
    (he : ¬Earlier (2*n)) (hs : Solitary 81 p n) : p=2 := by
  have hp := Nat.prime_of_mem_primeFactors hs.1
  have hl := low_double (by omega) hv
  have hg := (drop_two hn hv hw).1
  by_contra hp'
  rcases hs.shape (by omega) with ⟨i,hi⟩|⟨i,q,hq,_,hd,hb⟩
  · exact no_power hn hg p (i+1) hp hi
  have hq' : q≠2 := by
    intro hh
    rw [hh] at hd
    omega
  by_cases hi : i=0
  · rw [hi,pow_one] at hd
    have ho : ¬2∣n := by
      rw [hd]
      intro h
      rcases Nat.prime_two.dvd_mul.mp h with h|h
      · exact hp' ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
      exact hq' ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
    exact odd_semiprime hn hg hv ho hp hq hd
  rcases odd_options hp hp' (by omega) hb with h|h|h|h <;> rw [h] at hd
  · exact hw.ne' (nine_fall hq (.inl hd) hv).1
  · subst n
    exact he (by rw [show 2*(25*q)=50*q by omega];exact five_descent hq hv hw)
  · exact hw.ne' (nine_fall hq (.inr hd) hv).1
  subst n
  exact he (by rw [show 2*(49*q)=98*q by omega];exact seven_descent hq hv hw)

theorem joint_near (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1))
    (he : ¬Earlier (2*n)) :
    Simultaneous 81 n ∨ ∃ q : ℕ, q.Prime ∧ (n=32*q ∨ n=64*q) := by
  have hl := low_double (by omega) hv
  have hg := (drop_two hn hv hw).1
  have hp : ¬n.Prime := fun hp => no_power hn hg n 1 hp (pow_one _).symm
  rcases classify (H:=81) (by omega) (by omega) hp with h|⟨p,hs⟩
  · exact .inl h
  have h₂ := joint_odd hn hv hw he hs
  subst p
  rcases hs.shape (by omega) with ⟨i,hi⟩|⟨i,q,hq,_,hd,hb⟩
  · exact (no_power hn hg 2 (i+1) Nat.prime_two hi).elim
  have hi : i≤5 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤ i+1 by omega)
    omega
  by_cases h : i≤3
  · rw [pow_succ',mul_assoc] at hd
    subst n
    exact (he (by rw [show 2*(2*(2^i*q))=4*(2^i*q) by omega];exact binary_descent hq h hn hv hw)).elim
  refine .inr ⟨q,hq,?_⟩
  interval_cases i <;> omega

theorem joint32 (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1))
    (he : ¬Earlier (2*n)) : Simultaneous 32 n := by
  have hl := low_double (by omega) hv
  have hg := (drop_two hn hv hw).1
  have hp : ¬n.Prime := fun hp => no_power hn hg n 1 hp (pow_one _).symm
  rcases classify (H:=32) (by omega) (by omega) hp with h|⟨p,hs⟩
  · exact h
  have h' : Solitary 81 p n := by
    obtain ⟨hp₀,hp',ha⟩ := hs
    by_cases hh : 81≤n/p
    · exact ⟨hp₀,hh,fun q hq he => by have := ha q hq he;omega⟩
    rcases Solitary.shape (H:=32) (p:=p) ⟨hp₀,hp',ha⟩ (by omega) with ⟨i,hi⟩|⟨i,q,hq,_,hd,hb⟩
    · exact (no_power hn hg p (i+1) (Nat.prime_of_mem_primeFactors hp₀) hi).elim
    have h₀ : p≤p^(i+1) := Nat.le_self_pow (by omega) _
    have h₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp₀)
    have h₂ := Nat.mul_le_mul (h₀.trans hb.le) (show n/p≤81 by omega)
    omega
  have h₂ := joint_odd hn hv hw he h'
  subst p
  rcases hs.shape (by omega) with ⟨i,hi⟩|⟨i,q,hq,_,hd,hb⟩
  · exact (no_power hn hg 2 (i+1) Nat.prime_two hi).elim
  have hi : i≤3 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤ i+1 by omega)
    omega
  rw [pow_succ',mul_assoc] at hd
  subst n
  exact (he (by rw [show 2*(2*(2^i*q))=4*(2^i*q) by omega];exact binary_descent hq hi hn hv hw)).elim

end A211384Jump17
#print axioms A211384Jump17.joint_odd
#print axioms A211384Jump17.joint_near
#print axioms A211384Jump17.joint32
