import A211384EdgeTailCount

/-!
# Two forced patterns of shifted primes

Once U(t) is composite and the doubling quotient has not dropped,
every later prime p before 2m must be followed by a prime 2p−1.
Earlier shifted primes are controlled by the alternative U(t) prime.
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {m r s t p N : ℕ}

theorem tail_pairs (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hr : r.Prime) (hs : s.Prime) (hl : m<r) (hj : r<s)
    (h₁ : 3*s≤2*U t) (h₂ : mult 2 (U t)=3)
    (hp : p.Prime) (h₃ : U t<p) (h₄ : p<2*m) :
    mult 2 (p-1)=3 ∧ mult 2 p=3 ∧ (2*p-1).Prime ∧ p%3=1 := by
  have hd : 5000000<2*m := lt_of_not_ge fun h => no_edge (by omega) h ha
  have hx (i : ℕ) (h₅ : U t≤ i) (h₆ : i≤2*m-1) : mult 2 i=3 := by
    have h₇ := tail_anti hm ha hw ht hn he hr hs hl hj h₁ h₅ h₆
    have h₈ := (tail_facts hm ha hw ht hn he hr hs hl hj (by omega) h₆).2.2.1
    omega
  have h₅ := hx (p-1) (by omega) (by omega)
  have h₆ := hx p (by omega) (by omega)
  have h₇ := increasing (show 2*(p-1)<2*p-1 by omega)
  have h₈ := increasing (show 2*p-1<2*p by omega)
  have h₉ : a (2*p)≠a (2*p-1)+1 := by
    intro h
    exact he ⟨2*p,by omega,by omega,
      fun hy => ((Nat.dvd_prime hy).mp (dvd_mul_right 2 p)).elim (by omega) (by omega),
      by omega,by omega,h⟩
  rw [mult_eq 2 (p-1),h₅] at h₇
  rw [mult_eq 2 p,h₆] at h₈ h₉
  have h₁₀ := OMA.A211384.prime_increment p (by omega) hp
  have h₁₁ : (2*p-1).Prime := by
    by_contra! h
    apply he
    refine ⟨2*p-1,by omega,by omega,h,by omega,by omega,?_⟩
    rw [show 2*p-1-1=2*(p-1) by omega,mult_eq 2 (p-1),h₅]
    omega
  have h₁₂ : ¬3∣p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have h₁₃ : ¬3∣2*p-1 := fun h => ((Nat.dvd_prime h₁₁).mp h).elim (by omega) (by omega)
  exact ⟨h₅,h₆,h₁₁,by omega⟩

theorem chain_choice (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hr : r.Prime) (hs : s.Prime) (hl : m<r) (hj : r<s)
    (hp : p.Prime) (h₃ : p%3≠1 ∨ ¬(2*p-1).Prime) (h₄ : p<2*m) :
    ∀ P : Finset ℕ, (∀ t∈P, t.Prime ∧ s<t ∧ 3*t≤2*p ∧ ¬(U t).Prime) →
      P.card≤5 := by
  intro P hP
  apply tail_count hm ha hw ht hn he hr hs hl hj P
  intro t h
  obtain ⟨h₁,h₂,h₅,h₆⟩ := hP t h
  obtain ⟨i,hi⟩ := h₁.odd_of_ne_two (by omega)
  have h₇ : 2*U t=3*t-1 := by unfold U;omega
  refine ⟨h₁,h₂,by omega,?_⟩
  intro h₈
  have h₉ := (h₈.resolve_right (fun hw => h₆ hw.1)).1
  obtain ⟨_,_,h₁₀,h₁₁⟩ := tail_pairs hm ha hw ht hn he hr hs hl hj (by omega) h₉ hp (by omega) h₄
  exact h₃.elim (fun hh => hh h₁₁) (fun hh => hh h₁₀)

#print axioms tail_pairs
#print axioms chain_choice
end A211384Edge
