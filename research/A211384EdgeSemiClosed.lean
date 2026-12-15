import A211384EdgeSemiTable

/-!
# Both prime factors before an exceptional bad double are large
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {d p q : ℕ}

theorem semiprime_floor (hd : 3 ≤ d) (hu : Bad (2*d)) (hv : mult 2 d=2)
    (ha : a d=2*a (d-1)+1) (hp : p.Prime) (hq : q.Prime)
    (he : 2*d-1=p*q) (hl : p ≤ q) :
    6269 ≤ p ∧ p < q ∧ 19653316 ≤ d := by
  have h₁ : p < q := by
    by_contra! h
    exact (doubled_edge_obstruction hd hu hv ha).2 p 2 hp (by rw [sq];rwa [←le_antisymm hl h] at he)
  obtain ⟨_,hg,hg',_,hc,_⟩ := before_gcd hd hu hv ha hp hq he
  have h₂ : 5 ≤ p := by
    have := hp.two_le
    by_contra! h
    have h₃ : p=2 ∨ p=3 := by
      interval_cases p <;> omega
    rcases h₃ with rfl|rfl
    · exact (by decide : ¬(a 2).Coprime 6) hc
    · exact (by decide : ¬(a 3).Coprime 6) hc
  have h₃ := lower_table hp hq h₂ h₁ hc hg hg'
  have h₄ := Nat.mul_le_mul h₃ (show 6270 ≤ q by omega)
  exact ⟨h₃,h₁,by omega⟩

end A211384Edge
#print axioms A211384Edge.semiprime_floor
