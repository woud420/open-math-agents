import A211384Aligned24Next

/-!
# A checked cofactor sieve through 1117
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

private def factors : Array ℕ := #[
  0,2,0,2,3,2,5,2,0,2,3,2,0,2,313,2,3,2,7,2,17,2,3,2,37,2,5,2,3,2,13,2,7,2,3,2,5,2,11,2,
  3,2,0,2,1709,2,3,2,3373,2,11,2,3,2,17,2,5,2,3,2,7,2,0,2,3,2,5,2,0,2,3,2,11,2,7,2,3,2,
  2,2,5,2,3,2,4957,2,5,2,3,2,101,2,19,2,3,2,5,2,5,2,3,2,7,2,5,2,3,2,13,2,17,2,3,2,2,2,5,
  2,3,2,31,2,17,2,3,2,5,2,0,2,3,2,0,2,13,2,3,2,11,2,13,2,3,2,7,2,5,2,3,2,3217,2,433,2,3,
  2,5,2,7,2,3,2,89,2,17,2,3,2,19,2,6329,2,3,2,557,2,5,2,3,2,11,2,11,2,3,2,5,2,8707,2,3,
  2,0,2,7,2,3,2,71,2,7,2,3,2,11,2,5,2,3,2,5,2,13,2,3,2,5,2,2131,2,3,2,149,2,17,2,3,2,7,
  2,41,2,3,2,2,2,5,2,3,2,0,2,7,2,3,2,5,2,11,2,3,2,13,2,23,2,3,2,17,2,23,2,3,2,13,2,5,2,
  3,2,7,2,0,2,3,2,5,2,79,2,3,2,19,2,7,2,3,2,0,2,13,2,3,2,61,2,5,2,3,2,89,2,137,2,3,2,5,
  2,11,2,3,2,7,2,11,2,3,2,2,2,19,2,3,2,11,2,5,2,3,2,13,2,0,2,3,2,5,2,0,2,3,2,13,2,0,2,3,
  2,19,2,23,2,3,2,7,2,5,2,3,2,17,2,281,2,3,2,5,2,7,2,3,2,0,2,0,2,3,2,19,2,11,2,3,2,53,2,
  5,2,3,2,2,2,0,2,3,2,5,2,23,2,3,2,11,2,17,2,3,2,29,2,7,2,3,2,661,2,5,2,3,2,13,2,41,2,3,
  2,5,2,17,2,3,2,64783,2,19,2,3,2,7,2,29,2,3,2,23,2,5,2,3,2,2,2,7,2,3,2,5,2,7,2,3,2,17,
  2,0,2,3,2,11,2,41,2,3,2,5,2,5,2,3,2,7,2,0,2,3,2,5,2,331,2,3,2,29,2,7,2,3,2,13,2,0,2,3,
  2,0,2,5,2,3,2,19,2,11,2,3,2,5,2,31,2,3,2,7,2,13,2,3,2,5,2,17,2,3,2,11,2,5,2,3,2,877,2,
  31,2,3,2,5,2,19,2,3,2,727,2,173,2,3,2,11,2,0,2,3,2,7,2,5,2,3,2,2,2,29,2,3,2,5,2,7,2,3,
  2,23,2,7,2,3,2,0,2,37,2,3,2,2,2,5,2,3,2,11,2,13,2,3,2,5,2,53,2,3,2,17,2,2137,2,3,2,13,
  2,7,2,3,2,19,2,5,2,3,2,29,2,17,2,3,2,5,2,41,2,3,2,2741,2,11,2,3,2,7,2,11,2,3,2,13,2,5,
  2,3,2,103,2,7,2,3,2,5,2,0,2,3,2,0,2,23,2,3,2,19,2,13,2,3,2,103,2,5,2,3,2,7,2,31,2,3,2,
  5,2,31,2,3,2,229,2,7,2,3,2,5,2,11,2,3,2,2,2,5,2,3,2,23,2,661,2,3,2,5,2,443,2,3,2,7,2,
  17,2,3,2,19,2,11,2,3,2,61,2,5,2,3,2,5,2,226099,2,3,2,5,2,13,2,3,2,31,2,43,2,3,2,17,2,
  0,2,3,2,7,2,5,2,3,2,13,2,30307,2,3,2,5,2,7,2,3,2,11,2,271,2,3,2,11,2,29,2,3,2,29,2,5,
  2,3,2,13,2,23,2,3,2,5,2,0,2,3,2,5,2,359,2,3,2,191,2,7,2,3,2,367,2,5,2,3,2,1239001,2,
  11,2,3,2,5,2,17]

private def Allowed (x : ℕ) : Prop :=
  x ∈ ([268,270,276,280,310,330,336,396,400,460,508,540,556,600,606,612,640,642,660,732,750,768,772,828,856,936,940,1038,1086] : List ℕ)

private instance (x : ℕ) : Decidable (Allowed x) := by unfold Allowed;infer_instance

private def proper (d x : ℕ) : Prop := 1<d ∧ d<x ∧ d∣x
private instance (d x : ℕ) : Decidable (proper d x) := by unfold proper;infer_instance

private theorem check : ∀ i : Fin 849, let k := i.val+269
    let d := factors[i.val]!
    proper d k ∨ proper d (table5 k) ∨ Allowed (k-1) := by decide +kernel

private theorem filter_range (hk : k.Prime) (ha : (a k).Prime)
    (hl : 269≤k) (hu : k≤1117) : k-1 ∈ ([268,270,276,280,310,330,336,396,400,460,508,540,556,600,606,612,640,642,660,732,750,768,772,828,856,936,940,1038,1086] : List ℕ) := by
  let d := factors[k-269]!
  have hh : proper d k ∨ proper d (table5 k) ∨ Allowed (k-1) := by
    have hi := check ⟨k-269,by omega⟩
    dsimp only at hi
    rw [Nat.sub_add_cancel hl] at hi
    exact hi
  rcases hh with hh | hh | hh
  · exact (Nat.not_prime_of_dvd_of_ne hh.2.2 hh.1.ne' hh.2.1.ne hk).elim
  · rw [table_eq k hk.pos (by omega)] at hh
    exact (Nat.not_prime_of_dvd_of_ne hh.2.2 hh.1.ne' hh.2.1.ne ha).elim
  exact hh

theorem survivors (h : Aligned n p q l V) (hv : (V+1).Prime)
    (hm : ¬Earlier n) (hl : l+1≤1117) : l ∈ ([606,642,772,856,1038,1086] : List ℕ) := by
  obtain ⟨hk,_,he,hu,_⟩ := h.prime_upper hv
  have hi := filter_range hk (hu ▸ hv) (h.prime_descent_range hv hm).1 hl
  rw [Nat.add_sub_cancel] at hi
  have hc : l ∈ ([268,270,276,280,310,330,336,396,400,460,508,540,556,600,612,640,660,732,750,768,828,936,940] : List ℕ) ∨ l ∈ ([606,642,772,856,1038,1086] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    tauto
  rcases hc with hh|hh
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    exfalso
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hm (h.descend_269 he)
    · exact hm (h.descend_271 he)
    · exact hm (h.descend_277 he)
    · exact hm (h.descend_281 he)
    · exact hm (h.descend_311 he)
    · exact hm (h.descend_331 he)
    · exact hm (h.descend_337 he)
    · exact hm (h.descend_397 he)
    · exact hm (h.descend_401 he)
    · exact hm (h.descend_461 he)
    · exact hm (h.descend_509 he)
    · exact hm (h.descend_541 he)
    · exact hm (h.descend_557 he)
    · exact hm (h.descend_601 he)
    · exact hm (h.descend_613 he)
    · exact hm (h.descend_641 he)
    · exact hm (h.descend_661 he)
    · exact hm (h.descend_733 he)
    · exact hm (h.descend_751 he)
    · exact hm (h.descend_769 he)
    · exact hm (h.descend_829 he)
    · exact hm (h.descend_937 he)
    · exact hm (h.descend_941 he)
  exact hh

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.survivors
