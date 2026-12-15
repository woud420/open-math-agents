import A211384EdgeTriple

/-!
# Minimum tripling quotient at a prime before the first counterexample
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {m t N : ℕ}

theorem prime_triple (ht : 14≤t) (hp : t.Prime) (hn : 3*t<N)
    (he : ¬Earlier N) : 5*a t≤a (3*t) := by
  have h₀ := OMA.A211384.prime_increment t (by omega) hp
  have h₁ := A211384Global.triple (show 0<t-1 by omega)
  have h₂ := increasing (show 3*(t-1)<3*t-2 by omega)
  have h₃ := increasing (show 3*t-2<3*t-1 by omega)
  have h₄ := increasing (show 3*t-1<3*t by omega)
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
  have h₅ : a (3*t-1)≠a (3*t-2)+1 := by
    intro h
    exact he (earlier_even (i:=3*t-1) (by omega) (by omega) (by omega)
      (by rw [show 3*t-1-1=3*t-2 by omega];exact h))
  have h₆ : a (3*t)≠a (3*t-1)+1 := by
    intro h
    have hc : ¬(3*t).Prime := fun h' =>
      ((Nat.dvd_prime h').mp (dvd_mul_right 3 t)).elim (by omega) (by omega)
    exact he ⟨3*t,hn,by omega,hc,by omega,by omega,h⟩
  have h₇ : 4*a t<a (3*t) := by omega
  rw [mult_eq 3 t] at h₇ ⊢
  exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h₇)

theorem triple_eight (ht : 14≤t) (hp : t.Prime) (hn : 3*t<N)
    (he : ¬Earlier N) (hl : t%3≠2) : 8*a t≤a (3*t) := by
  have h₀ := prime_triple ht hp hn he
  have h₁ : ¬3∣t := fun h =>
    ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₂ := OMA.A211384.prime_increment t (by omega) hp
  have h₃ := (show 4∣a 3 by decide).trans (term_dvd (show 3∣t-1 by omega))
  have h₄ := (show 4∣a 3 by decide).trans (term_dvd (dvd_mul_right 3 t))
  rw [mult_eq 3 t] at h₀ h₄ ⊢
  have h₅ := Nat.le_of_mul_le_mul_right h₀ (pos t hp.pos)
  have h₆ : 4∣mult 3 t := by
    have h : Nat.Coprime 4 (a t) := by
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣a t)).pow_left 2
    exact h.dvd_of_dvd_mul_right h₄
  exact Nat.mul_le_mul_right _ (show 8 ≤ mult 3 t by omega)

theorem three_interval (hm : 13≤ m)
    (ha : a (2*m)=2*a (2*m-1)+1) (hw : mult 2 (2*m-1)=3)
    (ht : mult 2 m=3) (hn : 4*m-2<N) (he : ¬Earlier N)
    (hp : t.Prime) (hl : m<t) : 4*m-2<3*t := by
  by_contra! hu
  have h₀ := (all_twins hm ha hw ht hn he hp hl (by omega)).2
  have h₁ := triple_eight (by omega) hp (by omega) he h₀
  have h₂ := increasing.monotone hu
  rw [show 4*m-2=2*(2*m-1) by omega,mult_eq 2 (2*m-1),hw] at h₂
  have h₃ := mult_eq 2 m
  rw [ht] at h₃
  have h₄ := increasing hl
  omega

end A211384Edge
#print axioms A211384Edge.prime_triple
#print axioms A211384Edge.triple_eight
#print axioms A211384Edge.three_interval
