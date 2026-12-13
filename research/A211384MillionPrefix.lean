import A211384MillionBatch08
import A211384MillionBatch15

/-! # Recurrence verification through the entire look-up table -/

namespace A211384Million
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

theorem prefix_exact (n : ℕ) (hn : 0 < n) (hu : n ≤ 500000) :
    lookup n = a n ∧ (125000 < n → Good n) := by
  refine prefix_sound ?_ (extend (len:=175000) prefix400 prefix750) n hn hu
  intro m hm hm'
  rw [lookup,if_pos hm']
  exact (A211384Stream.prefix_exact _ hm hm').1

theorem lookup_exact (n : ℕ) (hn : 0 < n) (hu : n ≤ 500000) :
    lookup n = a n := (prefix_exact n hn hu).1

theorem first_half {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hl : n ≤ 500000) :
    a n = a (n-1)+1 ↔ n = 10 ∨ n = 25 := by
  by_cases h : n ≤ 250000
  · exact A211384Stream.bounded hn hc h
  exact ⟨fun hu => (hc (((prefix_exact n (by omega) hl).2 (by omega)).2 hu)).elim,by omega⟩

end A211384Million
