import A211384Aligned24Last

/-!
# The first surviving prime quotient in a least aligned counterexample
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

theorem prime_survivor (h : Aligned n p q l V) (hv : (V+1).Prime) (hm : ¬Earlier n) :
    (l+1=1039 ∧ V+1=968952258289) ∨ 1118≤l+1 := by
  by_cases hl : 1118≤l+1
  · exact .inr hl
  have hc := h.survivors hv hm (by omega)
  have he := (h.prime_upper hv).2.2.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hm (h.descend_607 he)).elim
  · exact (hm (h.descend_643 he)).elim
  · exact (hm (h.descend_773 he)).elim
  · exact (hm (h.descend_857 he)).elim
  · left
    rw [he,←table_eq 1038 (by decide) (by decide)]
    decide +kernel
  exact (hm (h.descend_1087 he)).elim

theorem prime_minimum (h : Aligned n p q l V) (hv : (V+1).Prime) (hm : ¬Earlier n) :
    1039≤l+1 ∧ 968952258289≤V+1 := by
  have hl : 1039≤l+1 := by have := h.prime_survivor hv hm;omega
  have ha : a 1039=968952258289 := by
    rw [←table_eq 1039 (by decide) (by decide)]
    decide +kernel
  exact ⟨hl,by rw [(h.prime_upper hv).2.2.2.1,←ha];exact increasing.monotone hl⟩

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.prime_survivor
#print axioms A211384Reflect19.Aligned.prime_minimum
