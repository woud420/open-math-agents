import A211384GreedyScan
import A211384FiveComplete

/-!
# The finite bound, the doubling estimate and odd prime powers below 59
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 24000000

theorem table_eq (n : ℕ) (hn : 0<n) (hu : n≤2500000) : table5 n=a n := by
  have hf := prefix_sound initial (by decide) range2000000
  apply longer (hint:=hint5) _ range2500000 n hn hu
  intro i hi he
  rw [table5,if_pos he]
  exact (hf i hi he).1

theorem seed_eq (i : ℕ) (hi : i≤4000) : seed i=a (2000000+500*i) := by
  have hf := prefix_sound initial (by decide) range2000000
  have hs := range4000000
  rw [sequence_eq] at hs
  exact mark_at (limit:=2000000) (base:=2000000) (count:=4000)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hi he => (hf i hi he).1)
    ((show seed 0=lookup 2000000 by decide +kernel).trans (hf _ (by decide) (by decide)).1)
    hs hi

theorem seed_zero : seed5 0=a 4000000 := mark.trans (seed_eq 4000 (by decide))

theorem seed5_eq (i : ℕ) (hi : i≤2000) : seed5 i=a (4000000+500*i) :=
  mark_at (by decide) (by decide) (by decide) (by decide) table_eq seed_zero range5000000 hi

theorem result : (∀ n, 4000000<n → n≤5000000 → Good n) ∧ 6∣a (47^4) :=
  five table_eq seed_zero range5000000 witness

theorem bounded (n : ℕ) (hn : n≤5000000) : ¬Bad n := by
  by_cases h : n≤4000000
  · exact no_bad _ h
  intro hu
  apply hu.2.1
  apply result.1 n (by omega) hn
  rw [hu.2.2.2.2,floorGap,if_neg (by omega)]
  omega

theorem composite_gap {n : ℕ} (hl : 169<n) (hu : n≤5000000) (hc : ¬n.Prime) :
    6<a n-a (n-1) := by
  by_cases h : n≤4000000
  · exact gap hl h hc
  have h₀ := mt (result.1 n (by omega) hu) hc
  rw [floorGap,if_neg (by omega)] at h₀
  omega

theorem growth {q : ℕ} (hq : 26≤q) (hu : q≤2500000) :
    8*a (2*q)≤a (q-1)^2 := scan_sound table_eq seed_eq seed5_eq scan4999 small_range hq hu

theorem square {p q : ℕ} (hp : p.Prime) (hq : 26≤q) (he : p+1=2*q)
    (hu : Bad (p^2)) (hb : q≤2500000) :
    a (q-1)<budget q (scale p) (missing (a q) (a (p-1))) :=
  large_budget hp hq he hu (by rw [he];exact growth hq hb)

theorem remaining (p k : ℕ) (hp : p.Prime) (hl : 3≤p) (hu : p<179) (hc : Bad (p^k)) :
    p=59 ∨ p=83 ∨ p=107 := bases table_eq bases_ok result.2 bounded hp hl hu hc

theorem powers {p k : ℕ} (hp : p.Prime) (hl : 3≤p) (hu : p<59) (hk : 2≤k) :
    a (p^k)=a (p^k-1)+1 ↔ p=5 ∧ k=2 :=
  odd_iff remaining hp hl hu hk

#print axioms bounded
#print axioms composite_gap
#print axioms growth
#print axioms square
#print axioms remaining
#print axioms powers
end A211384GreedyTable.Fifth
