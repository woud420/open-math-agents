import A211384GreedyRisePrevious
import A211384GreedyStreamLink

/-!
# Every tight counterexample has a prime factor exceeding 53
-/

namespace A211384GreedyTable.Fifth
open A211384Greedy

theorem tight_large {n : ℕ} (h : Tight n) : Large 53 n := by
  have ho : ¬2∣n := by
    intro h₂
    have := (h.prime Nat.prime_two h₂).1
    omega
  obtain ⟨p,hp,hd,hl⟩ := beyond47 h.bad ho
  by_cases ht : 53<p
  · exact ⟨p,hp,hd,ht⟩
  have hp' : p=53 := by
    interval_cases p <;> first | rfl | revert hp;decide
  have h₀ := (h.prime hp hd).2.1
  exact ((large_pair h.bad).1 ho).2 ((show 4∣p-1 by omega).trans h₀)

#print axioms tight_large
end A211384GreedyTable.Fifth
