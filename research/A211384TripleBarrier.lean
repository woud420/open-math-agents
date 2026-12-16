import A211384TripleLocal

/-!
# A squarefree example that passes every local recovery test
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple

theorem local78 : LocalTest 78 2 (2*2) := by
  intro q hq
  rw [show (78:ℕ).primeFactors = {2,3,13} by decide +kernel] at hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl <;> decide +kernel

theorem survives78 (p : ℕ) (hp : p ∈ (78:ℕ).primeFactors) (j : ℕ) :
    mult p (78/p)=2*AnyJump.lowerTerms p (78/p) 2 2 2 j ∧
      2*p^2 < mult p (78/p) ∧ p^2*a (78/p)<M 78 := by
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  have h := Nat.mul_div_cancel' hd
  constructor
  · exact quotient_local hp' (by omega) (by decide : 0<2)
      (by decide : 0<2*2) (by rw [h];exact local78)
      (by rw [h];decide +kernel) j
  rw [show (78:ℕ).primeFactors = {2,3,13} by decide +kernel] at hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> decide +kernel

theorem window78 :
    Squarefree 78 ∧ 78=2*(3*13) ∧ a 78=2*M 78 ∧ 3*a 77<2*a 78 ∧
    mult 2 77=54 ∧ mult 2 78=34 ∧ 2*a 78<a 100 := by
  decide +kernel

end Triple

end A211384Short
#print axioms A211384Short.Triple.local78
#print axioms A211384Short.Triple.survives78
#print axioms A211384Short.Triple.window78
