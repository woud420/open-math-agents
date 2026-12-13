import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

/-!
# The divisibility sequence for use with OpenAI Math on Lean 4.34.1

The definition and recurrence are adapted under Apache 2.0 from Left to Solve
at revision 399367a70921e6fe29da1977f4b5a033a50376c0, statement oeis-a211384
by @luciusacarr and reductions oeis-a211384.R1 and oeis-a211384.R1.H1.R1.
-/

namespace OMA.S_oeis_a211384

/-- The table through index `steps + 2`, with a dummy entry at index zero.
The constraint from `d = n` is automatic. For the proper divisors, take
the least common multiple of their terms and round up strictly. -/
def terms : ℕ → Array ℕ
  | 0 => #[0, 1, 3]
  | steps + 1 =>
    let prev := terms steps
    let n := steps + 3
    let multiple := (List.range n).foldl (fun acc d =>
      if 0 < d ∧ n % d = 0 then Nat.lcm acc (prev[d]?.getD 1) else acc) 1
    let last := prev[n - 1]?.getD 0
    prev.push ((last / multiple + 1) * multiple)

def a (n : ℕ) : ℕ :=
  (terms (n - 2))[n]?.getD 0

end OMA.S_oeis_a211384
namespace OMA.A211384

open OMA.S_oeis_a211384

private theorem terms_size (k : ℕ) : (terms k).size = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem terms_one (k : ℕ) : (terms k)[1]? = some 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : 1 < (terms k).size := by rw [terms_size]; omega
    rw [terms, Array.getElem?_push_lt hlt]
    simpa only [getElem?_pos (terms k) 1 hlt] using ih

private theorem pushed_value (xs : Array ℕ) (i x : ℕ) (hi : i = xs.size) :
    (xs.push x)[i]?.getD 0 = x := by
  subst i
  rw [getElem?_pos (xs.push x) xs.size (by simp), Array.getElem_push_eq]
  rfl

private theorem prime_fold (n : ℕ) (hp : n.Prime) (xs : Array ℕ)
    (hone : xs[1]? = some 1) (ds : List ℕ) (hds : ∀ d ∈ ds, d < n) :
    ds.foldl (fun acc d =>
      if 0 < d ∧ n % d = 0 then Nat.lcm acc (xs[d]?.getD 1) else acc) 1 = 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hlt := hds d (by simp)
    have htail : ∀ q ∈ ds, q < n := fun q hq => hds q (by simp [hq])
    rw [List.foldl_cons]
    by_cases h : 0 < d ∧ n % d = 0
    · have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2)
      have : d = 1 := hd.resolve_right (ne_of_lt hlt)
      subst d
      simpa [hone, h] using ih htail
    · simpa [h] using ih htail

/-- After the special initial value at two, every prime index increases the sequence by one. -/
theorem prime_increment (n : ℕ) (hn : 3 ≤ n) (hp : n.Prime) :
    a n = a (n - 1) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hprev : k + 3 - 1 - 2 = k := by omega
  have hcurr : k + 3 - 2 = k + 1 := by omega
  have hfold := prime_fold (k + 3) hp (terms k) (terms_one k) (List.range (k + 3))
    (fun d hd => List.mem_range.mp hd)
  rw [a, a, hcurr, hprev, terms, hfold]
  rw [pushed_value _ _ _ (terms_size k).symm]
  simp [show k + 3 - 1 = k + 2 by omega]

end OMA.A211384
namespace OMA.R_oeis_a211384_R1_H1_R1

open OMA.S_oeis_a211384

private theorem table_size (s : ℕ) : (terms s).size = s + 3 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem table_prefix {i t s : ℕ} (h : t ≤ s) (hi : i < t + 3) :
    (terms s)[i]? = (terms t)[i]? := by
  induction s, h using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    have hb : i < (terms s).size := by rw [table_size]; omega
    rw [terms, Array.getElem?_push_lt hb]
    simpa only [getElem?_pos (terms s) i hb] using ih

private theorem table_entry {s i : ℕ} (hi : i < s + 3) :
    (terms s)[i]? = some (a i) := by
  have hb : i < (terms (i - 2)).size := by rw [table_size]; omega
  rw [table_prefix (show i - 2 ≤ s by omega) (by omega), a, getElem?_pos (terms (i - 2)) i hb]
  rfl

/-- The array fold in the definition rounds to the next multiple of the lcm of earlier terms. -/
theorem recurrence (n : ℕ) (hn : 3 ≤ n) :
    a n = (a (n - 1) / n.properDivisors.lcm a + 1) * n.properDivisors.lcm a := by
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 3 := ⟨n - 3, by omega⟩
  let step := fun (acc d : ℕ) =>
    if 0 < d ∧ (s + 3) % d = 0 then Nat.lcm acc ((terms s)[d]?.getD 1) else acc
  have spec (ds : List ℕ) (acc z : ℕ) (bounded : ∀ d ∈ ds, d < s + 3) :
      ds.foldl step acc ∣ z ↔ acc ∣ z ∧
        ∀ d ∈ ds, d ∈ (s + 3).properDivisors → a d ∣ z := by
    induction ds generalizing acc with
    | nil => simp
    | cons d ds ih =>
      have hd := bounded d (by simp)
      have ht : ∀ e ∈ ds, e < s + 3 := fun e he => bounded e (by simp [he])
      rw [List.foldl_cons, ih _ ht]
      by_cases hm : d ∈ (s + 3).properDivisors
      · have hp := Nat.pos_of_mem_properDivisors hm
        have hmod := Nat.mod_eq_zero_of_dvd (Nat.mem_properDivisors.mp hm).1
        simp [step, hp, hmod, table_entry hd, Nat.lcm_dvd_iff, (Nat.mem_properDivisors.mp hm).1, hd, and_assoc]
      · have hskip : ¬ (0 < d ∧ (s + 3) % d = 0) :=
          fun h => hm (Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.2, hd⟩)
        have hnd : ¬ d ∣ s + 3 := fun h => hm (Nat.mem_properDivisors.mpr ⟨h, hd⟩)
        simp [step, hskip, hnd]
  have eqv (z : ℕ) : (List.range (s + 3)).foldl step 1 ∣ z ↔
      (s + 3).properDivisors.lcm a ∣ z := by
    rw [spec _ _ _ (fun _ => List.mem_range.mp), Finset.lcm_dvd_iff]
    simp only [one_dvd, true_and, List.mem_range]
    exact ⟨fun h d hd => h d (Nat.mem_properDivisors.mp hd).2 hd, fun h d _ => h d⟩
  have hlcm := Nat.dvd_antisymm ((eqv _).mpr dvd_rfl) ((eqv _).mp dvd_rfl)
  have hp : (terms s)[s + 3 - 1]? = some (a (s + 3 - 1)) := table_entry (by omega)
  conv_lhs => rw [a, show s + 3 - 2 = s + 1 by omega, terms]
  change (((terms s).push ((_ / (List.range (s + 3)).foldl step 1 + 1) * _))[s + 3]?).getD 0 = _
  rw [hlcm, hp]
  simp only [Option.getD_some]
  rw [← table_size s, Array.getElem?_push_size]
  rfl

/-- Divisibility of positive indices is inherited by the sequence terms. -/
theorem term_dvd {d n : ℕ} (hd : d ∣ n) : a d ∣ a n := by
  by_cases hn : 3 ≤ n
  · have hle := Nat.le_of_dvd (by omega : 0 < n) hd
    rcases Nat.lt_or_ge d n with h | h
    · have hm := Finset.dvd_lcm (f := a) (Nat.mem_properDivisors.mpr ⟨hd, h⟩)
      rw [recurrence n hn]
      exact dvd_trans hm (dvd_mul_left _ _)
    · have heq : d = n := by omega
      simp [heq]
  · obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · exact dvd_zero _
    · simp [Nat.eq_one_of_dvd_one hd]
    · rcases (Nat.dvd_prime Nat.prime_two).mp hd with hd | hd <;> subst d <;> decide

end OMA.R_oeis_a211384_R1_H1_R1

namespace A211384ABC
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

theorem pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : 3 ≤ n
    · rw [recurrence n ht]
      apply Nat.mul_pos (Nat.succ_pos _)
      apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      intro d hd
      exact (ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)).ne'
    · obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
      all_goals decide

theorem increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases hn : 3 ≤ n+1
  · have hm : 0 < (n+1).properDivisors.lcm a := by
      apply Nat.pos_of_ne_zero
      apply Finset.lcm_ne_zero_iff.mpr
      exact fun d hd => (pos d (Nat.pos_of_mem_properDivisors hd)).ne'
    rw [recurrence _ hn,Nat.add_sub_cancel, Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ hm
  · have h : n ≤ 1 := by omega
    interval_cases n <;> decide

end A211384ABC
