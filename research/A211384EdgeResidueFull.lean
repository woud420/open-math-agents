import A211384EdgeResidueDescent

/-!
# A single difference suffices at any semiprime divisor
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {k d w p q : ℕ}

theorem full_semiprime (hd : 26 ≤ d) (hk : 2 ≤ k) (hu : Bad (k*d))
    (hv : mult 2 d=2) (hb : a (d-1) ∣ a (k*d-1)-a ((k-1)*d))
    (hr : rise k d ≡ w [MOD a (d-1)]) (hw : w ≤ 2)
    (hl : 2*a d ≤ 5*a (d-1) ∨ (2∣a (d-1) ∧ a d ≤ 3*a (d-1)))
    (hp : p.Prime) (hq : q.Prime) (hs : d=p*q) :
    Earlier (k*d) := by
  have hi := difference_inverse hk (by omega : 1 < d) hu hb hr
  obtain ⟨_,ha,_,h₀,he⟩ := only_double hd hv hi hw hl
  exact semi_edge_descent hd hk hv ha h₀ he hp hq hs

theorem half_semiprime (hd : 26 ≤ d) (hk : 2 ≤ k) (hu : Bad (k*d))
    (hv : mult 2 d=2) (hb : a (d-1) ∣ 2*(a (k*d-1)-a ((k-1)*d)))
    (hr : 2*rise k d ≡ 2*w [MOD a (d-1)]) (hw : w ≤ 2)
    (hl : 2*a d ≤ 5*a (d-1))
    (hp : p.Prime) (hq : q.Prime) (hs : d=p*q)
    (ht : 3∣d-1 ∨ a (d-1)%12 ≠ 10 ∨ w ≠ 2 ∨ 4*a d ≠ 7*a (d-1)+2) :
    Earlier (k*d) := by
  exact (residue_descent hd hk hu hv hb hr hw hl (.inl ⟨p,q,hp,hq,hs⟩)).resolve_right
    (by omega)

end A211384Edge
#print axioms A211384Edge.full_semiprime
#print axioms A211384Edge.half_semiprime
