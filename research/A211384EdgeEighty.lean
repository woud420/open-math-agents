import A211384EdgeRowsA
import A211384EdgeRowsB
import A211384EdgeRowsC
import A211384EdgeReset

/-!
# A half quotient above eighty with no minimality assumption
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {m d N k : ℕ}

theorem covered_wide (hl : 2500000 ≤ m) (hu : m ≤ 2^128) : Wide m := by
  by_cases h : m < 607391251343343617
  · exact segmentA hl h
  by_cases h' : m < 65387756378940324008339439617
  · exact segmentB (by omega) h'
  exact segmentC (by omega) (by norm_num at hu; omega)

theorem eighty (hm : 13 ≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (hu : m ≤ 2^128) :
    81 ≤ mult 2 m ∧ 84 ≤ mult 3 m ∧ ((2*m-1).Prime → 83 ≤ mult 2 m) := by
  have hd : 5000000 < 2*m := lt_of_not_ge fun h => no_edge (by omega) h ha
  obtain ⟨h₁,h₂⟩ := wide_bound hm ha hw (covered_wide (by omega) hu)
  refine ⟨h₁,h₂,?_⟩
  intro hp
  have h₃ := (prime_nine hm hp ha hw).2.2.2
  have h₄ := (half_facts hm ha).2.2.1
  by_contra! h
  rw [mult_eq 2 m,show mult 2 m=81 by omega] at h₃
  omega

theorem eighty_double (hd : 26 ≤ d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hl : d ≤ 2^129) :
    81 ≤ mult 2 (d/2) ∧ 84 ≤ mult 3 (d/2) := by
  obtain ⟨⟨m,hm⟩,_,hw,_⟩ := exact_before (by omega) hu hv ha
  subst d
  rw [show 2*m/2=m by omega]
  obtain ⟨h₁,h₂,_⟩ := eighty (by omega) ha hw (by norm_num at hl ⊢;omega)
  exact ⟨h₁,h₂⟩

theorem eighty_descent (hk : 2 ≤ k) (hd : 26 ≤ d) (hc : ¬d.Prime)
    (hb : Bad (k*d)) (he : d-1∣k*d-1) (hv : mult 2 d=2)
    (hs : rise k d ≤ 2) (hl : 2*a d ≤ 5*a (d-1)) (hu : d ≤ 2^129)
    (hf : mult 2 (d/2) < 81 ∨ mult 3 (d/2) < 84 ∨
      ((d-1).Prime ∧ mult 2 (d/2) < 83)) : Earlier (k*d) := by
  by_contra hn
  obtain ⟨_,ha,_,hw,_⟩ := double_edge hk hd hc hb he hv hs hl hn
  obtain ⟨m,h⟩ := (at_double_drop hk hd hc hb he hn hv (by omega)).1
  subst d
  obtain ⟨h₁,h₂,h₃⟩ := eighty (by omega) ha hw (by norm_num at hu ⊢; omega)
  rw [show 2*m/2=m by omega] at hf
  rcases hf with h|h|⟨hp,h⟩
  · omega
  · omega
  exact h.not_ge (h₃ hp)

end A211384Edge
#print axioms A211384Edge.covered_wide
#print axioms A211384Edge.eighty
#print axioms A211384Edge.eighty_double
#print axioms A211384Edge.eighty_descent
