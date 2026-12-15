import A211384EdgeTail

/-!
# A neighboring prime or a step of two

Put U=(3t−1)/2. Where the doubling quotient does not drop, U prime
forces either Q₂(U)=6 or both Q₂(U)=3 and 2U−1=3t−2 prime. The nonprime case has step two and Q₂(U)=3.
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000

variable {m r s t u N : ℕ}

theorem prime_tail (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hr : r.Prime) (hs : s.Prime) (hp : t.Prime)
    (hl : m<r) (hj : r<s) (hu : s<t) (hb : 3*t≤4*m-2)
    (heq : 2*u=3*t-1) (hg : mult 2 u=mult 2 (u-1)) :
    (mult 2 u=3 ∧ a u=a (u-1)+2 ∧ ¬u.Prime ∧
      (2∣u → a (t-1)%9=6)) ∨
    (u.Prime ∧ t%4=1 ∧ a u=a (u-1)+1 ∧
      (mult 2 u=6 ∨ mult 2 u=3 ∧ (3*t-2).Prime)) := by
  obtain h|h|h := tail_regular hm ha hw ht hn he hr hs hp hl hj hu hb heq
  · omega
  · refine .inl ⟨h.1,h.2.1,h.2.2,?_⟩
    intro hd
    have h₄ := (show 3∣a 2 by decide).trans (term_dvd hd)
    have h₅ := (stable_prime hm ha hw ht hn he hr hs hp hl hj hu hb).2.2.1
    have h₆ := mult_eq 2 (u-1)
    rw [←hg,h.1,show 2*(u-1)=3*(t-1) by omega,mult_eq 3 (t-1),h₅] at h₆
    omega
  obtain ⟨h₀,h₁,h₂⟩ := h
  obtain ⟨v,hv⟩ := h₁.odd_of_ne_two (by omega)
  refine .inr ⟨h₁,by omega,h₂,?_⟩
  rcases h₀ with h₃|h₃
  · refine .inr ⟨h₃,?_⟩
    by_contra h
    have hd : 5000000<2*m := lt_of_not_ge fun h => no_edge (by omega) h ha
    have h₄ := increasing (show 2*(u-1)<3*t-2 by omega)
    have h₅ := increasing (show 3*t-2<2*u by omega)
    have h₆ : a (3*t-2)≠a (2*(u-1))+1 := by
      intro hx
      exact he ⟨3*t-2,by omega,by omega,h,by omega,by omega,
        by rw [show 3*t-2-1=2*(u-1) by omega,hx]⟩
    have h₇ : a (2*u)≠a (3*t-2)+1 := by
      intro hx
      exact he ⟨2*u,by omega,by omega,
        fun hy => ((Nat.dvd_prime hy).mp (dvd_mul_right 2 u)).elim (by omega) (by omega),
        by omega,by omega,by rw [show 2*u-1=3*t-2 by omega,hx]⟩
    rw [mult_eq 2 (u-1),←hg,h₃] at h₄ h₆
    rw [mult_eq 2 u,h₃] at h₅ h₇
    omega
  exact .inl h₃

#print axioms prime_tail
end A211384Edge
