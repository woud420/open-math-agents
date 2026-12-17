import A211384Dyn19Adjacent

/-!
# Strict comparison apart from consecutive quotients

For d=7, a multiple at or below n/3 receives a factor of at least
seven by integrality at the tripling step. For d=3, congruence modulo
three rules out equality.
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Adjacent
open A211384GreedyTable.Fifth
set_option maxHeartbeats 4000000
variable {p q n k l m u b c C X Y d t U V : ℕ}

theorem triple_seven (hb : 3*b≤n) (hu : Bad n) (he : ¬Earlier n) : 7*a b≤a n := by
  by_cases ht : b≤155
  · have := A211384Edge.initial_forty (d:=155) le_rfl (by decide)
    have := increasing.monotone ht
    have hn : 5000000<n := lt_of_not_ge fun h => bounded _ h hu
    have := increasing (show 2*155<n by omega)
    omega
  have hg : 6*a b<a (3*b) := by
    rcases le_total b (2^127) with h|h
    · exact growth (by omega) h (by omega)
    exact A211384Short.Mid.double_tenth h (by omega) hb he
  rw [mult_eq] at hg
  have h₁ := Nat.mul_le_mul_right (a b) (show 7≤ mult 3 b from Nat.lt_of_mul_lt_mul_right hg)
  rw [←mult_eq] at h₁
  exact h₁.trans (increasing.monotone hb)

theorem Pair.strict (h : Pair n p q k l U V) (hd : 5≤k-l) (hd' : k-l≤29) :
    V+(k-l)<U := by
  by_cases hx : 2*p≤q
  · exact h.far hx hd hd'
  by_cases hn : 9≤k-l
  · exact h.nine hn hd'
  have hp := h.odd
  have hq := h.sep
  have h₀ := h.high
  have h₁ := h.low'
  by_cases hs : k-l≤6
  · obtain ⟨m,u,hm,hj,h₂⟩ := fit_five (by omega : 2≤p) (by omega : p<q)
      h.bad h.low (by omega : k*p≤l*q+1) (by omega) hd hd'
    have h₃ : 20*(m*((m+1)*u))≤9*n := by
      rw [←mul_assoc]
      exact (Nat.mul_le_mul h₂ hj).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ h.high')
    have := h.from_grid hm hj (by decide : 2≤6) (six h₃ h.bad h.first).le
    omega
  obtain ⟨m,u,hm,hj,h₂⟩ := short_grid (by omega : 2≤p) (by omega : p<q)
    h.bad h.low (by omega : k*p≤l*q+1) (by omega) (by decide : 0<3) (by decide)
    (by omega) (by omega)
  have h₃ : 3*(m*((m+1)*u))≤n := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul h₂ hj).trans h.high'
  have := h.from_grid hm hj (by decide : 2≤7) (triple_seven h₃ h.bad h.first)
  have h₄ := h.left.eq_two_or_odd.resolve_left (by omega)
  have h₅ := h.right.eq_two_or_odd.resolve_left (by omega)
  have h₆ := h.low
  have h₇ := h.high'
  have h₈ := h.index
  have hp' : k*p%2=k%2 := by rw [Nat.mul_mod,h₄,mul_one,Nat.mod_mod]
  have hq' : l*q%2=l%2 := by rw [Nat.mul_mod,h₅,mul_one,Nat.mod_mod]
  omega

theorem strict_forward (hp : 3≤p) (ho : p<q) (hp' : p.Prime) (hq' : q.Prime)
    (hu : Bad n) (he : ¬Earlier n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q) :
    V+(k-l)<U ∨ (U=V+1 ∧ k=l+1) := by
  have h₀ := forward hp ho hp' hq' hu he ha hb hn hn'
  have h₁ := hp'.eq_two_or_odd.resolve_left (by omega)
  have h₂ := hq'.eq_two_or_odd.resolve_left (by omega)
  have h₃ : k*p%2=k%2 := by rw [Nat.mul_mod,h₁,mul_one,Nat.mod_mod]
  have h₄ : l*q%2=l%2 := by rw [Nat.mul_mod,h₂,mul_one,Nat.mod_mod]
  have h₅ := hu.1
  have h₆ := residue hp (by omega) hp' hq' hu ha hb
    (G:=3) ((by decide : 3∣a 2).trans (term_dvd (by omega)))
    ((by decide : 3∣a 2).trans (term_dvd (by omega)))
  unfold Nat.ModEq at h₆
  have h₇ := quotient_gap (d:=0) (by omega) ho hu ha hb (by simp)
  by_cases hd : 31≤k-l
  · exact .inl (forward_thirty_one (by omega) ho hu ha hb hn hn' hd)
  by_cases hs : k-l≤4
  · omega
  have hh : Pair n p q k l U V :=
    ⟨hu,he,hp',hq',hp,by omega,by omega,by omega,by omega,by omega,by omega,.inl ⟨ha,hb⟩⟩
  exact .inl (hh.strict (by omega) (by omega))

theorem strict_reverse (hp : 3≤p) (ho : p<q) (hp' : p.Prime) (hq' : q.Prime)
    (hu : Bad n) (he : ¬Earlier n)
    (ha : a (n-1)=a p*U) (hb : a n=a q*V) (hn : n-1=k*p) (hn' : n=l*q) :
    V+(k-l)<U := by
  have h₀ := reverse hp ho hp' hq' hu he ha hb hn hn'
  have h₁ := hp'.eq_two_or_odd.resolve_left (by omega)
  have h₂ := hq'.eq_two_or_odd.resolve_left (by omega)
  have h₃ : k*p%2=k%2 := by rw [Nat.mul_mod,h₁,mul_one,Nat.mod_mod]
  have h₄ : l*q%2=l%2 := by rw [Nat.mul_mod,h₂,mul_one,Nat.mod_mod]
  have h₅ := hu.1
  have h₆ := residue (by omega) hp hq' hp' hu hb ha
    (G:=3) ((by decide : 3∣a 2).trans (term_dvd (by omega)))
    ((by decide : 3∣a 2).trans (term_dvd (by omega)))
  unfold Nat.ModEq at h₆
  by_cases hd : 31≤k-l
  · exact reverse_thirty_one (by omega) ho hu ha hb hn hn' hd
  by_cases hs : k-l≤4
  · omega
  have hh : Pair n p q k l U V :=
    ⟨hu,he,hp',hq',hp,by omega,by omega,by omega,by omega,by omega,by omega,.inr ⟨ha,hb⟩⟩
  exact hh.strict (by omega) (by omega)

end A211384Dyn19
#print axioms A211384Dyn19.strict_forward
#print axioms A211384Dyn19.strict_reverse
