import A211384EdgeTriplesLow
import A211384EdgeTriplesHigh
import A211384EdgePrime

/-!
# The exceptional jump has a large half quotient through 2^129
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {m N k d : ℕ}

theorem below_power (hl : 2250000 ≤ m) (hu : m ≤ 2^128) : Interior m := by
  by_cases h : m < 1996945090484491869067
  · exact covered0 hl h
  exact covered120 (by omega) (by norm_num at hu; omega)

theorem nine_floor (hm : 13 ≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (hn : 4*m-2 < N) (he : ¬Earlier N) (hu : m ≤ 2^128) :
    9 ≤ mult 2 m ∧ 12 ≤ mult 3 m ∧ ((2*m-1).Prime → 11 ≤ mult 2 m) := by
  have hd : 5000000 < 2*m := lt_of_not_ge fun h => no_edge (by omega) h ha
  obtain ⟨h₁,h₂⟩ := interior_excludes hm ha hw hn he (below_power (by omega) hu)
  refine ⟨h₁,h₂,?_⟩
  intro hp
  have h₃ := (prime_nine hm hp ha hw).2.2.2
  have h₄ := (half_facts hm ha).2.2.1
  by_contra! h
  rw [mult_eq 2 m,show mult 2 m=9 by omega] at h₃
  omega

theorem small_half_descent (hk : 2 ≤ k) (hd : 26 ≤ d) (hc : ¬d.Prime)
    (hb : Bad (k*d)) (he : d-1∣k*d-1) (hv : mult 2 d=2)
    (hs : rise k d ≤ 2) (hl : 2*a d ≤ 5*a (d-1)) (hu : d ≤ 2^129)
    (hf : mult 2 (d/2) < 9 ∨ mult 3 (d/2) < 12 ∨
      ((d-1).Prime ∧ mult 2 (d/2) < 11)) : Earlier (k*d) := by
  by_contra hn
  obtain ⟨_,ha,_,hw,_⟩ := double_edge hk hd hc hb he hv hs hl hn
  obtain ⟨m,h⟩ := (at_double_drop hk hd hc hb he hn hv (by omega)).1
  subst d
  have h₀ := Nat.mul_le_mul_right (2*m) hk
  obtain ⟨h₁,h₂,h₃⟩ := nine_floor (by omega) ha hw (by omega : 4*m-2 < k*(2*m)) hn
    (by norm_num at hu ⊢; omega)
  rw [show 2*m/2=m by omega] at hf
  rcases hf with h|h|⟨hp,h⟩
  · omega
  · omega
  exact h.not_ge (h₃ hp)

end A211384Edge
#print axioms A211384Edge.below_power
#print axioms A211384Edge.nine_floor
#print axioms A211384Edge.small_half_descent
