import A211384MillionPrefix
import A211384MillionBatch16
import A211384MillionBatch17
import A211384MillionBatch18
import A211384MillionBatch19

/-!
# The A211384 conjecture through 1000000

The block proofs check the recurrence on the whole interval.
-/

namespace A211384Million
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

theorem checked : seed 1000 = a 1000000 ∧ ∀ n, 125000 < n → n ≤ 1000000 → Good n := by
  have hf : ∀ n, 0 < n → n ≤ 500000 → lookup n = a n :=
    fun n hn hu => (prefix_exact n hn hu).1
  have hs := sequence_sound hf (seed_zero.trans (hf 500000 (by decide) le_rfl))
    (by decide : 1000 ≤ 1000) (link (len:=250) (link (len:=250) (link (len:=250) segment50 segment100) segment150) segment200)
  refine ⟨hs.1,fun n hn hu => ?_⟩
  rcases le_or_gt n 500000 with h|h
  · exact (prefix_exact n (by omega) h).2 hn
  · exact hs.2 n h hu

theorem bounded {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) (hl : n ≤ 1000000) :
    a n = a (n-1)+1 ↔ n = 10 ∨ n = 25 := by
  by_cases h : n ≤ 250000
  · exact A211384Stream.bounded hn hc h
  exact ⟨fun hu => (hc ((checked.2 n (by omega) hl).2 hu)).elim,by omega⟩

theorem square {p : ℕ} (hp : p.Prime) (hl : p ≤ 1000) :
    a (p^2) = a (p^2-1)+1 ↔ p = 5 := by
  have hn : ¬ (p^2).Prime := Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
  have := hp.two_le
  rw [bounded (by nlinarith : 1 < p^2) hn ((Nat.pow_le_pow_left hl 2).trans (by decide : (1000:ℕ)^2 ≤ 1000000))]
  constructor
  · rintro (h|h)
    · by_cases hh : p ≤ 3 <;> nlinarith
    · nlinarith
  · rintro rfl; decide

end A211384Million
