import A211384Pairs

/-!
# An exponent lower bound from five verified terms

At 248976, use the terms at the cofactors of 2, 3, 7, 13, 19.
Only two indices exceed the lookup table. Both can be recovered
from a verified block endpoint in fewer than 500 steps.
-/

namespace A211384Floor

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Certificate A211384Table
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem earlier (n : ℕ) (hn : 0 < n) (hu : n ≤ 62500) : lookup n = a n :=
  (A211384Pairs.prefix_exact n hn hu).1

private theorem seed_eq {i : ℕ} (hi : i ≤ 125) : seed i = a (62500+500*i) := by
  have cut (m : ℕ) (hm : i ≤ m) (h : A211384Certificate.sequence hint lookup seed 0 m = true) :
      A211384Certificate.sequence hint lookup seed 0 i = true := by
    induction m with
    | zero => rwa [show i = 0 by omega]
    | succ m ih =>
      by_cases he : i = m+1
      · rwa [he]
      rw [A211384Certificate.sequence,Bool.and_eq_true] at h
      exact ih (by omega) h.1
  exact (sequence_sound earlier (seed_zero.trans (earlier _ (by decide) le_rfl))
    hi (cut 125 hi segment25)).1

private def entry (i k : ℕ) : ℕ := advance hint lookup (62500+500*i) (seed i) k

private theorem entry_eq {i k : ℕ} (hi : i < 125) (hk : k ≤ 500) (h : entry i k ≠ 0) :
    entry i k = a (62500+500*i+k) :=
  (advance_sound earlier (by omega) (by omega) (seed_eq (by omega : i ≤ 125)) h).1

private def combined (v w x y z : ℕ) : ℕ :=
  Nat.lcm v (Nat.lcm w (Nat.lcm x (Nat.lcm y z)))

private theorem jump : 4^229 < a 248976 := by
  have h : 4^229 < combined (entry 123 488) (entry 40 492)
      (lookup 35568) (lookup 19152) (lookup 13104) := by decide +kernel
  rw [entry_eq (by decide : 123 < 125) (by decide : 488 ≤ 500) (by decide +kernel),
      entry_eq (by decide : 40 < 125) (by decide : 492 ≤ 500) (by decide +kernel),
      earlier 35568 (by decide) (by decide), earlier 19152 (by decide) (by decide),
      earlier 13104 (by decide) (by decide)] at h
  refine h.trans_le (Nat.le_of_dvd (A211384Research.positive _ (by decide)) ?_)
  unfold combined
  exact Nat.lcm_dvd (term_dvd (by decide)) (Nat.lcm_dvd (term_dvd (by decide))
    (Nat.lcm_dvd (term_dvd (by decide)) (Nat.lcm_dvd (term_dvd (by decide)) (term_dvd (by decide)))))

theorem exponent {p j : ℕ} (hp : p.Prime) (hr : p%12 = 11) (he : a p = 4^j) :
    230 ≤ j := by
  have h := A211384Pairs.prime_lower hp hr he
  have hl := jump.trans (A211384Prefix.increasing (show 248976 < p by omega))
  rw [he] at hl
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (4:ℕ))).mp hl

end A211384Floor
