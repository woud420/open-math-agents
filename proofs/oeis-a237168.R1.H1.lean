import OMAReductions.R_oeis_a237168_R1

open OMA.S_oeis_a237168

/- Every n in [13, 3000] has a representation using one of these 23 choices of p.
   For the remaining prime q, trial division through 78 suffices since q < 78². -/

private def candidates : List ℕ :=
  [11, 13, 7, 17, 61, 233, 41, 619, 197, 151, 53, 97, 839, 433, 457, 929,
   181, 593, 37, 227, 541, 269, 251]

set_option maxRecDepth 4096 in
private theorem candidates_good : candidates.all (fun p =>
    decide (p.Prime ∧ (Nat.totient (p + 1) - 1).Prime ∧
      (Nat.totient (p + 1) + 1).Prime)) = true := by decide +kernel

private def primeTest (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range 77).all (fun j =>
    decide (q < (j + 2) * (j + 2) ∨ q % (j + 2) ≠ 0))

private theorem primeTest_sound {q : ℕ} (hq : q ≤ 6000) (ht : primeTest q = true) : q.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  refine Nat.prime_def_le_sqrt.mpr ⟨ht.1, ?_⟩
  intro m hm hs hd
  have hs' : Nat.sqrt q < 78 := Nat.sqrt_lt.mpr (by omega)
  have hm' : m - 2 ∈ List.range 77 := List.mem_range.mpr (by omega)
  have hn := ht.2 (m - 2) hm'
  rw [Nat.sub_add_cancel hm] at hn
  rcases hn with hl | hmod
  · exact (not_lt_of_ge (Nat.le_sqrt.mp hs)) hl
  · exact hmod (Nat.mod_eq_zero_of_dvd hd)

private def covered (n : ℕ) : Bool :=
  candidates.any (fun p => primeTest (2 * n - (2 * p + 1)))

set_option maxRecDepth 4096 in
private theorem allCovered : ∀ block : Fin 36, ∀ offset : Fin 83,
    covered (13 + block.val * 83 + offset.val) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a237168_R1.H1 := by
  intro n hlo hhi
  have idx : n = 13 + (n - 13) / 83 * 83 + (n - 13) % 83 := by omega
  have h := allCovered ⟨(n - 13) / 83, by omega⟩ ⟨(n - 13) % 83, Nat.mod_lt _ (by decide)⟩
  change covered (13 + (n - 13) / 83 * 83 + (n - 13) % 83) = true at h
  rw [← idx] at h
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.mp h
  have hp' := of_decide_eq_true (List.all_eq_true.mp candidates_good p hp)
  let q := 2 * n - (2 * p + 1)
  have hprime : q.Prime := primeTest_sound (by dsimp [q]; omega) hq
  have hpos := hprime.pos
  have heq : 2 * p + q + 1 = 2 * n := by dsimp [q] at hpos ⊢; omega
  apply (Set.ncard_pos (s := {t : ℕ × ℕ | P n t.1 t.2}) ?_).mpr
  · exact ⟨(p, q), heq, hp'.1, hprime, hp'.2⟩
  · apply ((Set.finite_le_nat (2 * n)).prod (Set.finite_le_nat (2 * n))).subset
    rintro ⟨p', q'⟩ hmem
    have heq' : 2 * p' + q' + 1 = 2 * n := hmem.1
    change p' ≤ 2 * n ∧ q' ≤ 2 * n
    omega
