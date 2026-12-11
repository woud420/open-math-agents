import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace SevenBoundaryCertificate

open scoped BigOperators
open OMA.S_oeis_a259544 SixGapCertificate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem diameter31_certificate :
  let f : ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s =>
    let t := 31
    (2 * p == q) ||
    (2 * r == q + s) ||
    (2 * s == r + t) ||
    (2 * r + 2 * s == 2 * q + 2 * t) ||
    (2 * q == p + r) ||
    (2 * p + 2 * q == 2 * r) ||
    (2 * p + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * p + 2 * s == 2 * t) ||
    (2 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * q == s) ||
    (2 * q + 2 * r == 2 * t) ||
    (4 * q + 2 * s == 2 * r + 2 * t) ||
    (2 * r == p + t) ||
    (2 * p + 4 * r == 2 * q + 2 * t) ||
    (4 * s == 2 * p + 2 * q + 2 * t) ||
    (4 * p + 2 * t == 2 * r + 2 * s) ||
    (2 * q + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * p + 2 * r == 2 * t) ||
    (2 * q + 2 * s == 2 * t) ||
    (2 * p + 2 * q == 2 * s) ||
    (2 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * q == r) ||
    (2 * r == q + t) ||
    (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
    (2 * p == r) ||
    (2 * r == p + s) ||
    (4 * r == 2 * p + 2 * q + 2 * s) ||
    (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
    (2 * q == p + s) ||
    (2 * s == q + t) ||
    (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * r) ||
    (4 * p + 2 * t == 2 * q + 2 * s) ||
    (2 * p + 4 * r == 2 * q + 2 * s) ||
    (4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * p + 2 * r == 2 * q + 2 * s) ||
    (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
    (2 * p + 4 * s == 2 * r + 2 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q == 2 * t) ||
    (2 * r + 2 * s == 2 * t) ||
    (2 * q == t) ||
    (2 * r == t) ||
    (2 * q == p + t) ||
    (2 * r == s) ||
    (4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * p + 2 * t == 2 * q + 2 * r) ||
    (2 * p == s) ||
    (2 * s == p + t) ||
    (4 * r == 2 * p + 2 * q + 2 * t) ||
    (4 * q + 2 * t == 2 * r + 2 * s) ||
    (2 * p + 4 * q == 2 * r + 2 * s) ||
    (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
    (2 * s == 2 * p + 2 * q + 2 * r) ||
    (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
    (4 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 4 * s) ||
    (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * q + 4 * r == 2 * s + 2 * t) ||
    (2 * q + 4 * r == 2 * p + 2 * t) ||
    (4 * q + 2 * r == 2 * s + 2 * t) ||
    (2 * p + 4 * r == 2 * s + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 3 * s) ||
    (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * r) ||
    (4 * p + 2 * r == 2 * q + 2 * t) ||
    (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * s) ||
    (2 * p == t) ||
    (2 * p + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 4 * s == 2 * r + 2 * t) ||
    (2 * s == t) ||
    (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * t) ||
    (4 * p + 2 * s == 2 * r + 2 * t) ||
    (3 * p + 3 * r == 2 * q + 2 * s) ||
    (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 3 * t) ||
    (2 * p + 2 * r + 2 * s == 3 * t) ||
    (s == 2 * p + 2 * r) ||
    (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * s == p + 3 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
    (4 * q == p + r + t) ||
    (4 * q == p + s + t) ||
    (3 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * t == 2 * p + 2 * r + 2 * s) ||
    (3 * q + t == 2 * p + 2 * s) ||
    (3 * q == r + t) ||
    (2 * p + 4 * q == 2 * s + 2 * t) ||
    (3 * r == q + t) ||
    (4 * r == p + s + t) ||
    (p + 4 * r == 3 * q + 3 * s) ||
    (p + 3 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 4 * t) ||
    (4 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * r + 2 * s == p + 3 * t) ||
    (3 * q == p + t) ||
    (3 * q == p + r + t) ||
    (2 * p + 4 * q == 2 * r + 2 * t) ||
    (3 * r == q + s) ||
    (2 * p + 2 * q + 2 * r == 3 * t) ||
    (3 * q + 3 * r == p + 4 * t) ||
    (3 * s == 2 * q + 2 * t) ||
    (3 * p + s == 2 * r) ||
    (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
    (4 * r + 2 * s == 2 * q + 2 * t) ||
    (r + s == 3 * p + 3 * q) ||
    (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
    (5 * q + r + s == 4 * p + 4 * t) ||
    (3 * p + 3 * q + 3 * r == 4 * s + t) ||
    (p + q + 5 * r + t == 4 * s) ||
    (3 * (r) == 1 * (p + q + s)) ||
    (3 * (q) == 1 * (p + r + s)) ||
    (3 * (r) == 1 * (p + q + 31)) ||
    (4 * (0 + q + 31) == 3 * (0 + p + r + 31)) ||
    (4 * (0 + r + 31) == 3 * (0 + q + s + 31)) ||
    (3 * (p + s) == 2 * (0 + q + 31)) ||
    (3 * (p + s) == 2 * (0 + r + 31)) ||
    (3 * (q + 31) == 2 * (0 + s + 31)) ||
    (3 * (q) == 1 * (0 + r + s)) ||
    (3 * (q) == 1 * (0 + p + r)) ||
    (4 * (q + r + s) == 3 * (0 + r + s + 31)) ||
    (4 * (p + q + r) == 3 * (0 + p + s + 31)) ||
    (2 * (0 + p + q + r) == 4 * (0 + 31)) ||
    (4 * (p + r + 31) == 3 * (p + q + s + 31)) ||
    (3 * (p + s) == 2 * (p + r + 31)) ||
    (4 * (r) == 1 * (p + q + s + 31)) ||
    (3 * (p + s) == 2 * (0 + q + s)) ||
    (4 * (0 + 31) == 2 * (q + r + s + 31)) ||
    (3 * (0 + s) == 2 * (0 + r + 31)) ||
    (4 * (p + q + r) == 3 * (0 + p + q + 31)) ||
    (3 * (q + r) == 2 * (0 + p + s)) ||
    ((p == 1 && q == 3 && r == 7 && s == 15)) ||
    ((p == 16 && q == 24 && r == 28 && s == 30))
  ∀ p ∈ Finset.Icc 1 27, ∀ q ∈ Finset.Icc (p+1) 28, ∀ r ∈ Finset.Icc (q+1) 29,
    ∀ s ∈ Finset.Icc (r+1) 30, f p q r s = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma diameter31_sound (p q r s : ℕ)
    (h : (let t := 31
    (2 * p == q) ||
    (2 * r == q + s) ||
    (2 * s == r + t) ||
    (2 * r + 2 * s == 2 * q + 2 * t) ||
    (2 * q == p + r) ||
    (2 * p + 2 * q == 2 * r) ||
    (2 * p + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * p + 2 * s == 2 * t) ||
    (2 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * q == s) ||
    (2 * q + 2 * r == 2 * t) ||
    (4 * q + 2 * s == 2 * r + 2 * t) ||
    (2 * r == p + t) ||
    (2 * p + 4 * r == 2 * q + 2 * t) ||
    (4 * s == 2 * p + 2 * q + 2 * t) ||
    (4 * p + 2 * t == 2 * r + 2 * s) ||
    (2 * q + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * p + 2 * r == 2 * t) ||
    (2 * q + 2 * s == 2 * t) ||
    (2 * p + 2 * q == 2 * s) ||
    (2 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * q == r) ||
    (2 * r == q + t) ||
    (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
    (2 * p == r) ||
    (2 * r == p + s) ||
    (4 * r == 2 * p + 2 * q + 2 * s) ||
    (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
    (2 * q == p + s) ||
    (2 * s == q + t) ||
    (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * r) ||
    (4 * p + 2 * t == 2 * q + 2 * s) ||
    (2 * p + 4 * r == 2 * q + 2 * s) ||
    (4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * p + 2 * r == 2 * q + 2 * s) ||
    (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
    (2 * p + 4 * s == 2 * r + 2 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q == 2 * t) ||
    (2 * r + 2 * s == 2 * t) ||
    (2 * q == t) ||
    (2 * r == t) ||
    (2 * q == p + t) ||
    (2 * r == s) ||
    (4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * p + 2 * t == 2 * q + 2 * r) ||
    (2 * p == s) ||
    (2 * s == p + t) ||
    (4 * r == 2 * p + 2 * q + 2 * t) ||
    (4 * q + 2 * t == 2 * r + 2 * s) ||
    (2 * p + 4 * q == 2 * r + 2 * s) ||
    (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
    (2 * s == 2 * p + 2 * q + 2 * r) ||
    (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
    (4 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 4 * s) ||
    (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * q + 4 * r == 2 * s + 2 * t) ||
    (2 * q + 4 * r == 2 * p + 2 * t) ||
    (4 * q + 2 * r == 2 * s + 2 * t) ||
    (2 * p + 4 * r == 2 * s + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 3 * s) ||
    (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * r) ||
    (4 * p + 2 * r == 2 * q + 2 * t) ||
    (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * s) ||
    (2 * p == t) ||
    (2 * p + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 4 * s == 2 * r + 2 * t) ||
    (2 * s == t) ||
    (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * t) ||
    (4 * p + 2 * s == 2 * r + 2 * t) ||
    (3 * p + 3 * r == 2 * q + 2 * s) ||
    (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 3 * t) ||
    (2 * p + 2 * r + 2 * s == 3 * t) ||
    (s == 2 * p + 2 * r) ||
    (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * s == p + 3 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
    (4 * q == p + r + t) ||
    (4 * q == p + s + t) ||
    (3 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * t == 2 * p + 2 * r + 2 * s) ||
    (3 * q + t == 2 * p + 2 * s) ||
    (3 * q == r + t) ||
    (2 * p + 4 * q == 2 * s + 2 * t) ||
    (3 * r == q + t) ||
    (4 * r == p + s + t) ||
    (p + 4 * r == 3 * q + 3 * s) ||
    (p + 3 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 4 * t) ||
    (4 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * r + 2 * s == p + 3 * t) ||
    (3 * q == p + t) ||
    (3 * q == p + r + t) ||
    (2 * p + 4 * q == 2 * r + 2 * t) ||
    (3 * r == q + s) ||
    (2 * p + 2 * q + 2 * r == 3 * t) ||
    (3 * q + 3 * r == p + 4 * t) ||
    (3 * s == 2 * q + 2 * t) ||
    (3 * p + s == 2 * r) ||
    (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
    (4 * r + 2 * s == 2 * q + 2 * t) ||
    (r + s == 3 * p + 3 * q) ||
    (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
    (5 * q + r + s == 4 * p + 4 * t) ||
    (3 * p + 3 * q + 3 * r == 4 * s + t) ||
    (p + q + 5 * r + t == 4 * s) ||
    (3 * (r) == 1 * (p + q + s)) ||
    (3 * (q) == 1 * (p + r + s)) ||
    (3 * (r) == 1 * (p + q + 31)) ||
    (4 * (0 + q + 31) == 3 * (0 + p + r + 31)) ||
    (4 * (0 + r + 31) == 3 * (0 + q + s + 31)) ||
    (3 * (p + s) == 2 * (0 + q + 31)) ||
    (3 * (p + s) == 2 * (0 + r + 31)) ||
    (3 * (q + 31) == 2 * (0 + s + 31)) ||
    (3 * (q) == 1 * (0 + r + s)) ||
    (3 * (q) == 1 * (0 + p + r)) ||
    (4 * (q + r + s) == 3 * (0 + r + s + 31)) ||
    (4 * (p + q + r) == 3 * (0 + p + s + 31)) ||
    (2 * (0 + p + q + r) == 4 * (0 + 31)) ||
    (4 * (p + r + 31) == 3 * (p + q + s + 31)) ||
    (3 * (p + s) == 2 * (p + r + 31)) ||
    (4 * (r) == 1 * (p + q + s + 31)) ||
    (3 * (p + s) == 2 * (0 + q + s)) ||
    (4 * (0 + 31) == 2 * (q + r + s + 31)) ||
    (3 * (0 + s) == 2 * (0 + r + 31)) ||
    (4 * (p + q + r) == 3 * (0 + p + q + 31)) ||
    (3 * (q + r) == 2 * (0 + p + s)) ||
    ((p == 1 && q == 3 && r == 7 && s == 15)) ||
    ((p == 16 && q == 24 && r == 28 && s == 30))) = true) :
    let z : Fin 6 → ℕ := fun i =>
      if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else 31
    (∃ u v : Finset (Fin 6), u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ i ∈ u, z i) * v.card = (∑ i ∈ v, z i) * u.card) ∨
    (p = 1 ∧ q = 3 ∧ r = 7 ∧ s = 15) ∨ (p = 16 ∧ q = 24 ∧ r = 28 ∧ s = 30) := by
  dsimp only at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · left
    refine ⟨{1}, {0, 2}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{4}, {3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3, 4}, {2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {1, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2}, {0, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 4}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 4}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 5}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {0, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 3, 4}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1}, {0, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2, 4}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{4}, {2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3, 4}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {0, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 5}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3}, {0, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 4}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 5}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 5}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 5}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2}, {0, 1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3, 4}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 4}, {1, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {0, 1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 1, 2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 5}, {2, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 4}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2, 3}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 5}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3, 4}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 5}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 1, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 2, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 4}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 4}, {1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 3}, {0, 1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 5}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 5}, {1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 1, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 1, 2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3, 4}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 1, 2, 3}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 4}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {0, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 2, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3, 4}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 3, 4}, {1, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 2, 3, 4}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 2, 3, 4}, {0, 1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2, 3, 5}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2, 3, 5}, {0, 1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 2, 5}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 3, 5}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 5}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {0, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2}, {0, 1, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3, 4}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2, 3}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 1, 2, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 3, 5}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{3}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 4}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 5}, {2, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{0, 4}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{1, 2, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · left
    refine ⟨{2, 3}, {0, 1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · apply Or.inr ∘ Or.inl
    simpa only [and_assoc] using h
  · apply Or.inr ∘ Or.inr
    simpa only [and_assoc] using h


theorem diameter31_classification (p q r s : ℕ)
    (h01 : 0 < p) (h12 : p < q) (h23 : q < r) (h34 : r < s) (h45 : s < 31) :
    let z : Fin 6 → ℕ := fun i =>
      if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else 31
    (∃ u v : Finset (Fin 6), u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ i ∈ u, z i) * v.card = (∑ i ∈ v, z i) * u.card) ∨
    (p = 1 ∧ q = 3 ∧ r = 7 ∧ s = 15) ∨ (p = 16 ∧ q = 24 ∧ r = 28 ∧ s = 30) := by
  apply diameter31_sound
  exact diameter31_certificate p (by simp only [Finset.mem_Icc]; omega)
    q (by simp only [Finset.mem_Icc]; omega)
    r (by simp only [Finset.mem_Icc]; omega)
    s (by simp only [Finset.mem_Icc]; omega)


theorem first_diameter31_no_extension :
    ¬ hasDistinctMeans ({0, 1, 3, 7, 15, 31, 32} : Finset ℕ) := by
  intro h
  have heq := h {0, 32} {1, 31} (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne : ({0, 32} : Finset ℕ) ≠ {1, 31} := by decide
  exact hne heq

theorem second_diameter31_no_extension :
    ¬ hasDistinctMeans ({0, 16, 24, 28, 30, 31, 32} : Finset ℕ) := by
  intro h
  have heq := h {0, 32} {16} (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne : ({0, 32} : Finset ℕ) ≠ {16} := by decide
  exact hne heq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma witness_1 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powersetCard 1,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma witness_2 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powersetCard 2,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma witness_3 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powersetCard 3,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma witness_4 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powersetCard 4,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma witness_5 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powersetCard 5,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma witness_6 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powersetCard 6,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma witness_7 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powersetCard 7,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
lemma witness_seven : hasDistinctMeans ({1, 3, 13, 16, 51, 71, 75} : Finset ℕ) := by
  intro u v hu hv hu0 hv0 heq
  have hup : 1 ≤ u.card := Finset.card_pos.mpr hu0
  have hub : u.card ≤ 7 := by
    have := Finset.card_le_card hu
    norm_num at this
    exact this
  have cases : u.card = 1 ∨ u.card = 2 ∨ u.card = 3 ∨ u.card = 4 ∨ u.card = 5 ∨ u.card = 6 ∨ u.card = 7 := by omega
  rcases cases with h | h | h | h | h | h | h
  · exact witness_1 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact witness_2 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact witness_3 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact witness_4 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact witness_5 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact witness_6 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact witness_7 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
theorem seven_upper : a 7 ≤ 75 := by
  apply Nat.sInf_le
  refine ⟨{1, 3, 13, 16, 51, 71, 75}, by decide, ?_, witness_seven⟩
  decide

theorem distinct_means_subset {s t : Finset ℕ} (hst : t ⊆ s)
    (hs : hasDistinctMeans s) : hasDistinctMeans t := by
  intro u v hu hv hu0 hv0 h
  exact hs u v (hu.trans hst) (hv.trans hst) hu0 hv0 h

theorem a_succ_gt_of_exists (n : ℕ)
    (hex : ∃ m, ∃ s : Finset ℕ, s.card = n + 1 ∧
      (∀ x ∈ s, 0 < x ∧ x ≤ m) ∧ hasDistinctMeans s) :
    a n + 1 ≤ a (n + 1) := by
  apply le_csInf
  · exact hex
  · rintro m ⟨s, hs, hb, hg⟩
    have hn : s.Nonempty := Finset.card_pos.mp (by omega)
    let x := s.max' hn
    have hx : x ∈ s := Finset.max'_mem s hn
    have hcard : (s.erase x).card = n := by
      rw [Finset.card_erase_of_mem hx, hs]
      omega
    have hbound : ∀ y ∈ s.erase x, 0 < y ∧ y ≤ x - 1 := by
      intro y hy
      have hylt : y < x := Finset.lt_max'_of_mem_erase_max' s hn hy
      have hyS : y ∈ s := (Finset.mem_erase.mp hy).2
      have hyp := (hb y hyS).1
      omega
    have ha : a n ≤ x - 1 := Nat.sInf_le ⟨s.erase x, hcard, hbound,
      distinct_means_subset (Finset.erase_subset _ _) hg⟩
    have hxm := (hb x hx).2
    have hxp := (hb x hx).1
    omega

theorem seven_lower_from_six (h6 : a 6 = 32) : 33 ≤ a 7 := by
  have h := a_succ_gt_of_exists 6
    ⟨75, {1, 3, 13, 16, 51, 71, 75}, by decide, by decide, witness_seven⟩
  rw [h6] at h
  exact h


theorem six_diameter (S : Finset ℕ) (hc : S.card = 6) (hg : hasDistinctMeans S) :
    (S.orderEmbOfFin hc) 0 + 31 ≤ (S.orderEmbOfFin hc) 5 := by
  let e := S.orderEmbOfFin hc
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  change e 0 + 31 ≤ e 5
  by_contra hn
  have hd : e 5 ≤ e 0 + 30 := by omega
  by_cases h1 : e 1 = e 0 + 1
  · exact six_set_first_gap_one S hc hd h1 hg
  · by_cases h2 : e 1 = e 0 + 2
    · exact six_set_first_gap_two S hc hd h2 hg
    · have h3 : e 0 + 3 ≤ e 1 := by omega
      exact six_set_first_gap_at_least_three S hc hd h3 hg

theorem no_seven_below34 (S : Finset ℕ) (hc : S.card = 7)
    (hb : S ⊆ Finset.Icc 1 33) : ¬ hasDistinctMeans S := by
  intro hg
  let e := S.orderEmbOfFin hc
  let v : Fin 7 → ℕ := e
  have hmem (i : Fin 7) : v i ∈ S := S.orderEmbOfFin_mem hc i
  have h01 : v 0 < v 1 := e.strictMono (by decide)
  have h12 : v 1 < v 2 := e.strictMono (by decide)
  have h23 : v 2 < v 3 := e.strictMono (by decide)
  have h34 : v 3 < v 4 := e.strictMono (by decide)
  have h45 : v 4 < v 5 := e.strictMono (by decide)
  have h56 : v 5 < v 6 := e.strictMono (by decide)
  have hlo : 1 ≤ v 0 := (Finset.mem_Icc.mp (hb (hmem 0))).1
  have hhi : v 6 ≤ 33 := (Finset.mem_Icc.mp (hb (hmem 6))).2
  let e6 : Fin 6 ↪ ℕ := (Fin.castLEEmb (by decide : 6 ≤ 7)).trans e.toEmbedding
  let T : Finset ℕ := Finset.univ.map e6
  have hTcard : T.card = 6 := by simp [T]
  have hTsub : T ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hmem ⟨i.val, by omega⟩
  have hTgood : hasDistinctMeans T := by
    intro u w hu hw hu0 hw0 heq
    exact hg u w (hu.trans hTsub) (hw.trans hTsub) hu0 hw0 heq
  have hTlow (x : ℕ) (hx : x ∈ T) : v 0 ≤ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    fin_cases i <;> simp [e6, v, e, Fin.castLEEmb]
  have hThigh (x : ℕ) (hx : x ∈ T) : x ≤ v 5 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    fin_cases i <;> simp [e6, v, e, Fin.castLEEmb]
  let eT := T.orderEmbOfFin hTcard
  have hTlo : v 0 ≤ eT 0 := hTlow _ (T.orderEmbOfFin_mem hTcard 0)
  have hThi : eT 5 ≤ v 5 := hThigh _ (T.orderEmbOfFin_mem hTcard 5)
  have hTd := six_diameter T hTcard hTgood
  change eT 0 + 31 ≤ eT 5 at hTd
  have hv0 : v 0 = 1 := by omega
  have hv5 : v 5 = 32 := by omega
  have hv6 : v 6 = 33 := by omega
  let p := v 1 - 1
  let q := v 2 - 1
  let r := v 3 - 1
  let s := v 4 - 1
  have hp : 0 < p := by dsimp [p]; omega
  have hpq : p < q := by dsimp [p, q]; omega
  have hqr : q < r := by dsimp [q, r]; omega
  have hrs : r < s := by dsimp [r, s]; omega
  have hs : s < 31 := by dsimp [s]; omega
  rcases diameter31_classification p q r s hp hpq hqr hrs hs with hcollision | hfirst | hsecond
  · obtain ⟨u, w, hu, hw, hne, heq⟩ := hcollision
    let z : Fin 6 → ℕ := fun i =>
      if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else 31
    change (∑ i ∈ u, z i) * w.card = (∑ i ∈ w, z i) * u.card at heq
    have hz (i : Fin 6) : e6 i = 1 + z i := by
      change v ⟨i.val, by omega⟩ = 1 + z i
      fin_cases i <;> simp [z, p, q, r, s] <;> omega
    have hsum (a : Finset (Fin 6)) :
        (∑ x ∈ a.map e6, x) = a.card * 1 + ∑ i ∈ a, z i := by
      rw [Finset.sum_map]
      calc
        _ = ∑ i ∈ a, (1 + z i) := Finset.sum_congr rfl (fun i _ => hz i)
        _ = _ := by simp [Finset.sum_add_distrib]
    have hset (a : Finset (Fin 6)) : a.map e6 ⊆ S := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact hmem ⟨i.val, by omega⟩
    apply hne
    apply Finset.map_injective e6
    apply hg (u.map e6) (w.map e6) (hset u) (hset w)
      (Finset.map_nonempty.mpr hu) (Finset.map_nonempty.mpr hw)
    rw [hsum, hsum, Finset.card_map, Finset.card_map, Nat.add_mul, Nat.add_mul, heq]
    have hbase : u.card * 1 * w.card = w.card * 1 * u.card := by ac_rfl
    rw [hbase]
  · obtain ⟨hp1, hq3, hr7, hs15⟩ := hfirst
    have hv1 : v 1 = 2 := by dsimp [p] at hp1; omega
    have h1 : 1 ∈ S := hv0 ▸ hmem 0
    have h2 : 2 ∈ S := hv1 ▸ hmem 1
    have h32 : 32 ∈ S := hv5 ▸ hmem 5
    have h33 : 33 ∈ S := hv6 ▸ hmem 6
    have heq := hg {1,33} {2,32} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by decide) (by decide) (by decide)
    exact (by decide : ({1,33} : Finset ℕ) ≠ {2,32}) heq
  · obtain ⟨hp16, hq24, hr28, hs30⟩ := hsecond
    have hv1 : v 1 = 17 := by dsimp [p] at hp16; omega
    have h1 : 1 ∈ S := hv0 ▸ hmem 0
    have h17 : 17 ∈ S := hv1 ▸ hmem 1
    have h33 : 33 ∈ S := hv6 ▸ hmem 6
    have heq := hg {1,33} {17} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by intro x hx; simp only [Finset.mem_singleton] at hx; subst x; exact h17) (by decide) (by decide) (by decide)
    exact (by decide : ({1,33} : Finset ℕ) ≠ {17}) heq

theorem seven_lower34 : 34 ≤ a 7 := by
  refine le_csInf ⟨75, {1, 3, 13, 16, 51, 71, 75}, by decide, by decide, witness_seven⟩ ?_
  intro m ⟨S, hc, hb, hg⟩
  by_contra hn
  have hsub : S ⊆ Finset.Icc 1 33 := by
    intro x hx
    have hxbound := hb x hx
    simp only [Finset.mem_Icc]
    omega
  exact no_seven_below34 S hc hsub hg

theorem seven_bound_from_remaining
    (h : ∀ m : ℕ, 34 ≤ m → m ≤ 63 → ∀ S : Finset ℕ,
      S.card = 7 → (∀ x ∈ S, 0 < x ∧ x ≤ m) → ¬ hasDistinctMeans S) :
    64 ≤ a 7 := by
  refine le_csInf ⟨75, {1, 3, 13, 16, 51, 71, 75}, by decide, by decide, witness_seven⟩ ?_
  intro m ⟨S, hc, hb, hg⟩
  by_contra hn
  have ha : a 7 ≤ m := Nat.sInf_le ⟨S, hc, hb, hg⟩
  exact h m (by have := seven_lower34; omega) (by omega) S hc hb hg


set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem diameter32_certificate :
  let f : ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s =>
    let t := 32
    (2 * p == q) ||
    (2 * r == q + s) ||
    (2 * s == r + t) ||
    (2 * r + 2 * s == 2 * q + 2 * t) ||
    (2 * q == p + r) ||
    (2 * p + 2 * q == 2 * r) ||
    (2 * p + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * p + 2 * s == 2 * t) ||
    (2 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * q == s) ||
    (2 * q + 2 * r == 2 * t) ||
    (4 * q + 2 * s == 2 * r + 2 * t) ||
    (2 * r == p + t) ||
    (2 * p + 4 * r == 2 * q + 2 * t) ||
    (4 * s == 2 * p + 2 * q + 2 * t) ||
    (4 * p + 2 * t == 2 * r + 2 * s) ||
    (2 * q + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * p + 2 * r == 2 * t) ||
    (2 * q + 2 * s == 2 * t) ||
    (2 * p + 2 * q == 2 * s) ||
    (2 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * q == r) ||
    (2 * r == q + t) ||
    (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
    (2 * p == r) ||
    (2 * r == p + s) ||
    (4 * r == 2 * p + 2 * q + 2 * s) ||
    (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
    (2 * q == p + s) ||
    (2 * s == q + t) ||
    (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * r) ||
    (4 * p + 2 * t == 2 * q + 2 * s) ||
    (2 * p + 4 * r == 2 * q + 2 * s) ||
    (4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * p + 2 * r == 2 * q + 2 * s) ||
    (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
    (2 * p + 4 * s == 2 * r + 2 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q == 2 * t) ||
    (2 * r + 2 * s == 2 * t) ||
    (2 * q == t) ||
    (2 * r == t) ||
    (2 * q == p + t) ||
    (2 * r == s) ||
    (4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * p + 2 * t == 2 * q + 2 * r) ||
    (2 * p == s) ||
    (2 * s == p + t) ||
    (4 * r == 2 * p + 2 * q + 2 * t) ||
    (4 * q + 2 * t == 2 * r + 2 * s) ||
    (2 * p + 4 * q == 2 * r + 2 * s) ||
    (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
    (2 * s == 2 * p + 2 * q + 2 * r) ||
    (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
    (4 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 4 * s) ||
    (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * q + 4 * r == 2 * s + 2 * t) ||
    (2 * q + 4 * r == 2 * p + 2 * t) ||
    (4 * q + 2 * r == 2 * s + 2 * t) ||
    (2 * p + 4 * r == 2 * s + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 3 * s) ||
    (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * r) ||
    (4 * p + 2 * r == 2 * q + 2 * t) ||
    (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * s) ||
    (2 * p == t) ||
    (2 * p + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 4 * s == 2 * r + 2 * t) ||
    (2 * s == t) ||
    (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * t) ||
    (4 * p + 2 * s == 2 * r + 2 * t) ||
    (3 * p + 3 * r == 2 * q + 2 * s) ||
    (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 3 * t) ||
    (2 * p + 2 * r + 2 * s == 3 * t) ||
    (s == 2 * p + 2 * r) ||
    (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * s == p + 3 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
    (4 * q == p + r + t) ||
    (4 * q == p + s + t) ||
    (3 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * t == 2 * p + 2 * r + 2 * s) ||
    (3 * q + t == 2 * p + 2 * s) ||
    (3 * q == r + t) ||
    (2 * p + 4 * q == 2 * s + 2 * t) ||
    (3 * r == q + t) ||
    (4 * r == p + s + t) ||
    (p + 4 * r == 3 * q + 3 * s) ||
    (p + 3 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 4 * t) ||
    (4 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * r + 2 * s == p + 3 * t) ||
    (3 * q == p + t) ||
    (3 * q == p + r + t) ||
    (2 * p + 4 * q == 2 * r + 2 * t) ||
    (3 * r == q + s) ||
    (2 * p + 2 * q + 2 * r == 3 * t) ||
    (3 * q + 3 * r == p + 4 * t) ||
    (3 * s == 2 * q + 2 * t) ||
    (3 * p + s == 2 * r) ||
    (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
    (4 * r + 2 * s == 2 * q + 2 * t) ||
    (r + s == 3 * p + 3 * q) ||
    (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
    (5 * q + r + s == 4 * p + 4 * t) ||
    (3 * p + 3 * q + 3 * r == 4 * s + t) ||
    (p + q + 5 * r + t == 4 * s) ||
    (3 * (r) == 1 * (p + q + s)) ||
    (3 * (q) == 1 * (p + r + s)) ||
    (3 * (r) == 1 * (p + q + t)) ||
    (4 * (0 + q + t) == 3 * (0 + p + r + t)) ||
    (4 * (0 + r + t) == 3 * (0 + q + s + t)) ||
    (3 * (p + s) == 2 * (0 + q + t)) ||
    (3 * (p + s) == 2 * (0 + r + t)) ||
    (3 * (q + t) == 2 * (0 + s + t)) ||
    (3 * (q) == 1 * (0 + r + s)) ||
    (3 * (q) == 1 * (0 + p + r)) ||
    (4 * (q + r + s) == 3 * (0 + r + s + t)) ||
    (4 * (p + q + r) == 3 * (0 + p + s + t)) ||
    (2 * (0 + p + q + r) == 4 * (0 + t)) ||
    (4 * (p + r + t) == 3 * (p + q + s + t)) ||
    (3 * (p + s) == 2 * (p + r + t)) ||
    (4 * (r) == 1 * (p + q + s + t)) ||
    (3 * (p + s) == 2 * (0 + q + s)) ||
    (4 * (0 + t) == 2 * (q + r + s + t)) ||
    (3 * (0 + s) == 2 * (0 + r + t)) ||
    (4 * (p + q + r) == 3 * (0 + p + q + t)) ||
    (3 * (q + r) == 2 * (0 + p + s)) ||
    (3 * (p + t) == 2 * (0 + r + t)) ||
    (3 * (0 + r) == 2 * (0 + p + t)) ||
    (4 * (p + q + s) == 3 * (0 + q + r + t)) ||
    (4 * (p + r + s) == 3 * (0 + q + r + t)) ||
    (4 * (p + q + t) == 3 * (0 + p + s + t)) ||
    (3 * (q + r) == 2 * (p + q + t)) ||
    (2 * (0 + q + r) == 3 * (0 + s)) ||
    (3 * (q + s) == 2 * (0 + s + t)) ||
    (4 * (p + r + s) == 3 * (p + q + s + t)) ||
    (5 * (0 + s) == 2 * (0 + p + q + r + t)) ||
    (2 * (q + r + s) == 3 * (0 + t)) ||
    (3 * (0 + s) == 2 * (p + q + t)) ||
    (4 * (q + s) == 2 * (0 + p + r + t)) ||
    (3 * (0 + r) == 2 * (0 + q + s)) ||
    (3 * (q + r) == 2 * (0 + r + s)) ||
    (4 * (p + q + s) == 3 * (0 + p + r + s)) ||
    (3 * (r) == 1 * (0 + p + t)) ||
    (3 * (q + t) == 2 * (p + r + t)) ||
    (2 * (0 + r + s) == 3 * (p + t)) ||
    (4 * (p + q) == 2 * (0 + q + r + s)) ||
    (3 * (p + q) == 2 * (0 + s + t))
  ∀ p ∈ Finset.Icc 1 28, ∀ q ∈ Finset.Icc (p+1) 29, ∀ r ∈ Finset.Icc (q+1) 30,
    ∀ s ∈ Finset.Icc (r+1) 31, f p q r s = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma diameter32_sound (p q r s : ℕ)
    (h : (let t := 32
    (2 * p == q) ||
    (2 * r == q + s) ||
    (2 * s == r + t) ||
    (2 * r + 2 * s == 2 * q + 2 * t) ||
    (2 * q == p + r) ||
    (2 * p + 2 * q == 2 * r) ||
    (2 * p + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * p + 2 * s == 2 * t) ||
    (2 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * q == s) ||
    (2 * q + 2 * r == 2 * t) ||
    (4 * q + 2 * s == 2 * r + 2 * t) ||
    (2 * r == p + t) ||
    (2 * p + 4 * r == 2 * q + 2 * t) ||
    (4 * s == 2 * p + 2 * q + 2 * t) ||
    (4 * p + 2 * t == 2 * r + 2 * s) ||
    (2 * q + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * p + 2 * r == 2 * t) ||
    (2 * q + 2 * s == 2 * t) ||
    (2 * p + 2 * q == 2 * s) ||
    (2 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * q == r) ||
    (2 * r == q + t) ||
    (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
    (2 * p == r) ||
    (2 * r == p + s) ||
    (4 * r == 2 * p + 2 * q + 2 * s) ||
    (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
    (2 * q == p + s) ||
    (2 * s == q + t) ||
    (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * r) ||
    (4 * p + 2 * t == 2 * q + 2 * s) ||
    (2 * p + 4 * r == 2 * q + 2 * s) ||
    (4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * p + 2 * r == 2 * q + 2 * s) ||
    (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
    (2 * p + 4 * s == 2 * r + 2 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q == 2 * t) ||
    (2 * r + 2 * s == 2 * t) ||
    (2 * q == t) ||
    (2 * r == t) ||
    (2 * q == p + t) ||
    (2 * r == s) ||
    (4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * p + 2 * t == 2 * q + 2 * r) ||
    (2 * p == s) ||
    (2 * s == p + t) ||
    (4 * r == 2 * p + 2 * q + 2 * t) ||
    (4 * q + 2 * t == 2 * r + 2 * s) ||
    (2 * p + 4 * q == 2 * r + 2 * s) ||
    (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
    (2 * s == 2 * p + 2 * q + 2 * r) ||
    (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
    (4 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 4 * s) ||
    (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * q + 4 * r == 2 * s + 2 * t) ||
    (2 * q + 4 * r == 2 * p + 2 * t) ||
    (4 * q + 2 * r == 2 * s + 2 * t) ||
    (2 * p + 4 * r == 2 * s + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 3 * s) ||
    (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * r) ||
    (4 * p + 2 * r == 2 * q + 2 * t) ||
    (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * s) ||
    (2 * p == t) ||
    (2 * p + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 4 * s == 2 * r + 2 * t) ||
    (2 * s == t) ||
    (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * t) ||
    (4 * p + 2 * s == 2 * r + 2 * t) ||
    (3 * p + 3 * r == 2 * q + 2 * s) ||
    (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 3 * t) ||
    (2 * p + 2 * r + 2 * s == 3 * t) ||
    (s == 2 * p + 2 * r) ||
    (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * s == p + 3 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
    (4 * q == p + r + t) ||
    (4 * q == p + s + t) ||
    (3 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * t == 2 * p + 2 * r + 2 * s) ||
    (3 * q + t == 2 * p + 2 * s) ||
    (3 * q == r + t) ||
    (2 * p + 4 * q == 2 * s + 2 * t) ||
    (3 * r == q + t) ||
    (4 * r == p + s + t) ||
    (p + 4 * r == 3 * q + 3 * s) ||
    (p + 3 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 4 * t) ||
    (4 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * r + 2 * s == p + 3 * t) ||
    (3 * q == p + t) ||
    (3 * q == p + r + t) ||
    (2 * p + 4 * q == 2 * r + 2 * t) ||
    (3 * r == q + s) ||
    (2 * p + 2 * q + 2 * r == 3 * t) ||
    (3 * q + 3 * r == p + 4 * t) ||
    (3 * s == 2 * q + 2 * t) ||
    (3 * p + s == 2 * r) ||
    (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
    (4 * r + 2 * s == 2 * q + 2 * t) ||
    (r + s == 3 * p + 3 * q) ||
    (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
    (5 * q + r + s == 4 * p + 4 * t) ||
    (3 * p + 3 * q + 3 * r == 4 * s + t) ||
    (p + q + 5 * r + t == 4 * s) ||
    (3 * (r) == 1 * (p + q + s)) ||
    (3 * (q) == 1 * (p + r + s)) ||
    (3 * (r) == 1 * (p + q + t)) ||
    (4 * (0 + q + t) == 3 * (0 + p + r + t)) ||
    (4 * (0 + r + t) == 3 * (0 + q + s + t)) ||
    (3 * (p + s) == 2 * (0 + q + t)) ||
    (3 * (p + s) == 2 * (0 + r + t)) ||
    (3 * (q + t) == 2 * (0 + s + t)) ||
    (3 * (q) == 1 * (0 + r + s)) ||
    (3 * (q) == 1 * (0 + p + r)) ||
    (4 * (q + r + s) == 3 * (0 + r + s + t)) ||
    (4 * (p + q + r) == 3 * (0 + p + s + t)) ||
    (2 * (0 + p + q + r) == 4 * (0 + t)) ||
    (4 * (p + r + t) == 3 * (p + q + s + t)) ||
    (3 * (p + s) == 2 * (p + r + t)) ||
    (4 * (r) == 1 * (p + q + s + t)) ||
    (3 * (p + s) == 2 * (0 + q + s)) ||
    (4 * (0 + t) == 2 * (q + r + s + t)) ||
    (3 * (0 + s) == 2 * (0 + r + t)) ||
    (4 * (p + q + r) == 3 * (0 + p + q + t)) ||
    (3 * (q + r) == 2 * (0 + p + s)) ||
    (3 * (p + t) == 2 * (0 + r + t)) ||
    (3 * (0 + r) == 2 * (0 + p + t)) ||
    (4 * (p + q + s) == 3 * (0 + q + r + t)) ||
    (4 * (p + r + s) == 3 * (0 + q + r + t)) ||
    (4 * (p + q + t) == 3 * (0 + p + s + t)) ||
    (3 * (q + r) == 2 * (p + q + t)) ||
    (2 * (0 + q + r) == 3 * (0 + s)) ||
    (3 * (q + s) == 2 * (0 + s + t)) ||
    (4 * (p + r + s) == 3 * (p + q + s + t)) ||
    (5 * (0 + s) == 2 * (0 + p + q + r + t)) ||
    (2 * (q + r + s) == 3 * (0 + t)) ||
    (3 * (0 + s) == 2 * (p + q + t)) ||
    (4 * (q + s) == 2 * (0 + p + r + t)) ||
    (3 * (0 + r) == 2 * (0 + q + s)) ||
    (3 * (q + r) == 2 * (0 + r + s)) ||
    (4 * (p + q + s) == 3 * (0 + p + r + s)) ||
    (3 * (r) == 1 * (0 + p + t)) ||
    (3 * (q + t) == 2 * (p + r + t)) ||
    (2 * (0 + r + s) == 3 * (p + t)) ||
    (4 * (p + q) == 2 * (0 + q + r + s)) ||
    (3 * (p + q) == 2 * (0 + s + t))) = true) :
    let z : Fin 6 → ℕ := fun i =>
      if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else 32
    ∃ u v : Finset (Fin 6), u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ i ∈ u, z i) * v.card = (∑ i ∈ v, z i) * u.card := by
  dsimp only at h ⊢
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · refine ⟨{1}, {0, 2}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{4}, {3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {1, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3, 4}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1}, {0, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 4}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{4}, {2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 4}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 5}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 5}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {1, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {2, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 5}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3, 4}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 5}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3}, {0, 1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 5}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 5}, {1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 2, 3}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3, 4}, {1, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 3, 4}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 3, 4}, {0, 1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3, 5}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3, 5}, {0, 1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 5}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3, 5}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 5}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 1, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3, 4}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 2, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 5}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 5}, {2, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 5}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 4}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 4}, {0, 1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 5}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega


theorem diameter32_collision (p q r s : ℕ)
    (h01 : 0 < p) (h12 : p < q) (h23 : q < r) (h34 : r < s) (h45 : s < 32) :
    let z : Fin 6 → ℕ := fun i =>
      if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else 32
    ∃ u v : Finset (Fin 6), u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ i ∈ u, z i) * v.card = (∑ i ∈ v, z i) * u.card := by
  apply diameter32_sound
  exact diameter32_certificate p (by simp only [Finset.mem_Icc]; omega)
    q (by simp only [Finset.mem_Icc]; omega)
    r (by simp only [Finset.mem_Icc]; omega)
    s (by simp only [Finset.mem_Icc]; omega)


lemma prefix_no_collision (S : Finset ℕ) (hg : hasDistinctMeans S)
    (e : Fin 6 ↪ ℕ) (he : ∀ i, e i ∈ S) (base : ℕ) (z : Fin 6 → ℕ)
    (hz : ∀ i, e i = base + z i) :
    ¬ ∃ u w : Finset (Fin 6), u.Nonempty ∧ w.Nonempty ∧ u ≠ w ∧
      (∑ i ∈ u, z i) * w.card = (∑ i ∈ w, z i) * u.card := by
  rintro ⟨u, w, hu, hw, hne, heq⟩
  have hsum (a : Finset (Fin 6)) :
      (∑ x ∈ a.map e, x) = a.card * base + ∑ i ∈ a, z i := by
    rw [Finset.sum_map]
    calc
      _ = ∑ i ∈ a, (base + z i) := Finset.sum_congr rfl (fun i _ => hz i)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hset (a : Finset (Fin 6)) : a.map e ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact he i
  apply hne
  apply Finset.map_injective e
  apply hg (u.map e) (w.map e) (hset u) (hset w)
    (Finset.map_nonempty.mpr hu) (Finset.map_nonempty.mpr hw)
  rw [hsum, hsum, Finset.card_map, Finset.card_map, Nat.add_mul, Nat.add_mul, heq]
  have hbase : u.card * base * w.card = w.card * base * u.card := by ac_rfl
  rw [hbase]

theorem no_seven_below35 (S : Finset ℕ) (hc : S.card = 7)
    (hb : S ⊆ Finset.Icc 1 34) : ¬ hasDistinctMeans S := by
  intro hg
  let e := S.orderEmbOfFin hc
  let v : Fin 7 → ℕ := e
  have hmem (i : Fin 7) : v i ∈ S := S.orderEmbOfFin_mem hc i
  have h01 : v 0 < v 1 := e.strictMono (by decide)
  have h12 : v 1 < v 2 := e.strictMono (by decide)
  have h23 : v 2 < v 3 := e.strictMono (by decide)
  have h34 : v 3 < v 4 := e.strictMono (by decide)
  have h45 : v 4 < v 5 := e.strictMono (by decide)
  have h56 : v 5 < v 6 := e.strictMono (by decide)
  have hlo : 1 ≤ v 0 := (Finset.mem_Icc.mp (hb (hmem 0))).1
  have hhi : v 6 ≤ 34 := (Finset.mem_Icc.mp (hb (hmem 6))).2
  let e6 : Fin 6 ↪ ℕ := (Fin.castLEEmb (by decide : 6 ≤ 7)).trans e.toEmbedding
  let T : Finset ℕ := Finset.univ.map e6
  have hTcard : T.card = 6 := by simp [T]
  have hTsub : T ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hmem ⟨i.val, by omega⟩
  have hTgood : hasDistinctMeans T := by
    intro u w hu hw hu0 hw0 heq
    exact hg u w (hu.trans hTsub) (hw.trans hTsub) hu0 hw0 heq
  have hTlow (x : ℕ) (hx : x ∈ T) : v 0 ≤ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    fin_cases i <;> simp [e6, v, e, Fin.castLEEmb]
  have hThigh (x : ℕ) (hx : x ∈ T) : x ≤ v 5 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    fin_cases i <;> simp [e6, v, e, Fin.castLEEmb]
  let eT := T.orderEmbOfFin hTcard
  have hTlo : v 0 ≤ eT 0 := hTlow _ (T.orderEmbOfFin_mem hTcard 0)
  have hThi : eT 5 ≤ v 5 := hThigh _ (T.orderEmbOfFin_mem hTcard 5)
  have hTd := six_diameter T hTcard hTgood
  change eT 0 + 31 ≤ eT 5 at hTd
  have hmax (x : ℕ) (hx : x ∈ S) : x ≤ v 6 := by
    have hxrange : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, hi⟩ := hxrange
    have hle : i ≤ (6 : Fin 7) := by omega
    have hmono := e.monotone hle
    change v i ≤ v 6 at hmono
    change v i = x at hi
    omega
  have ha : a 7 ≤ v 6 := Nat.sInf_le ⟨S, hc, (by
    intro x hx
    exact ⟨(Finset.mem_Icc.mp (hb hx)).1, hmax x hx⟩), hg⟩
  have hv6 : v 6 = 34 := by have := seven_lower34; omega
  have hdiam : v 0 + 31 ≤ v 5 := by omega
  have hsmall : v 5 ≤ v 0 + 32 := by omega
  let p := v 1 - v 0
  let q := v 2 - v 0
  let r := v 3 - v 0
  let s := v 4 - v 0
  let t := v 5 - v 0
  have hp : 0 < p := by dsimp [p]; omega
  have hpq : p < q := by dsimp [p, q]; omega
  have hqr : q < r := by dsimp [q, r]; omega
  have hrs : r < s := by dsimp [r, s]; omega
  have hst : s < t := by dsimp [s, t]; omega
  have ht31 : t = 31 ∨ t = 32 := by dsimp [t]; omega
  let z : Fin 6 → ℕ := fun i =>
    if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else t
  have hz (i : Fin 6) : e6 i = v 0 + z i := by
    change v ⟨i.val, by omega⟩ = v 0 + z i
    fin_cases i <;> simp [z, p, q, r, s, t] <;> omega
  have he (i : Fin 6) : e6 i ∈ S := hmem ⟨i.val, by omega⟩
  have hnocol := prefix_no_collision S hg e6 he (v 0) z hz
  rcases ht31 with ht | ht
  · have hs31 : s < 31 := by omega
    rcases diameter31_classification p q r s hp hpq hqr hrs hs31 with hc | hf | hs
    · apply hnocol
      simpa [z, ht] using hc
    · obtain ⟨hp1, hq3, hr7, hs15⟩ := hf
      have hv1r : v 1 = v 0 + 1 := by dsimp [p] at hp1; omega
      have hv2r : v 2 = v 0 + 3 := by dsimp [q] at hq3; omega
      have hv5r : v 5 = v 0 + 31 := by dsimp [t] at ht; omega
      by_cases hbase : v 0 = 1
      · have hv0 : v 0 = 1 := hbase
        have hv0 : v 0 = 1 := by omega
        have hv1 : v 1 = 2 := by omega
        have hv2 : v 2 = 4 := by omega
        have hv5 : v 5 = 32 := by omega
        have hm1 : 1 ∈ S := hv0 ▸ hmem 0
        have hm2 : 2 ∈ S := hv1 ▸ hmem 1
        have hm4 : 4 ∈ S := hv2 ▸ hmem 2
        have hm32 : 32 ∈ S := hv5 ▸ hmem 5
        have hm34 : 34 ∈ S := hv6 ▸ hmem 6
        have heq := hg {4, 32} {2, 34} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by decide) (by decide) (by decide)
        exact (by decide : ({4, 32} : Finset ℕ) ≠ {2, 34}) heq
      · have hv0 : v 0 = 2 := by omega
        have hv0 : v 0 = 2 := by omega
        have hv1 : v 1 = 3 := by omega
        have hv5 : v 5 = 33 := by omega
        have hm2 : 2 ∈ S := hv0 ▸ hmem 0
        have hm3 : 3 ∈ S := hv1 ▸ hmem 1
        have hm33 : 33 ∈ S := hv5 ▸ hmem 5
        have hm34 : 34 ∈ S := hv6 ▸ hmem 6
        have heq := hg {2, 34} {3, 33} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by decide) (by decide) (by decide)
        exact (by decide : ({2, 34} : Finset ℕ) ≠ {3, 33}) heq
    · obtain ⟨hp16, hq24, hr28, hs30⟩ := hs
      have hv1r : v 1 = v 0 + 16 := by dsimp [p] at hp16; omega
      have hv2r : v 2 = v 0 + 24 := by dsimp [q] at hq24; omega
      have hv3r : v 3 = v 0 + 28 := by dsimp [r] at hr28; omega
      have hv4r : v 4 = v 0 + 30 := by dsimp [s] at hs30; omega
      have hv5r : v 5 = v 0 + 31 := by dsimp [t] at ht; omega
      by_cases hbase : v 0 = 1
      · have hv0 : v 0 = 1 := hbase
        have hv0 : v 0 = 1 := by omega
        have hv1 : v 1 = 17 := by omega
        have hv2 : v 2 = 25 := by omega
        have hv3 : v 3 = 29 := by omega
        have hv4 : v 4 = 31 := by omega
        have hm1 : 1 ∈ S := hv0 ▸ hmem 0
        have hm17 : 17 ∈ S := hv1 ▸ hmem 1
        have hm25 : 25 ∈ S := hv2 ▸ hmem 2
        have hm29 : 29 ∈ S := hv3 ▸ hmem 3
        have hm31 : 31 ∈ S := hv4 ▸ hmem 4
        have hm34 : 34 ∈ S := hv6 ▸ hmem 6
        have heq := hg {17, 25, 29, 31} {17, 34} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by decide) (by decide) (by decide)
        exact (by decide : ({17, 25, 29, 31} : Finset ℕ) ≠ {17, 34}) heq
      · have hv0 : v 0 = 2 := by omega
        have hv0 : v 0 = 2 := by omega
        have hv1 : v 1 = 18 := by omega
        have hm2 : 2 ∈ S := hv0 ▸ hmem 0
        have hm18 : 18 ∈ S := hv1 ▸ hmem 1
        have hm34 : 34 ∈ S := hv6 ▸ hmem 6
        have heq := hg {2, 34} {18} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by intro x hx; simp only [Finset.mem_singleton] at hx; subst x; assumption) (by decide) (by decide) (by decide)
        exact (by decide : ({2, 34} : Finset ℕ) ≠ {18}) heq
  · have hs32 : s < 32 := by omega
    have hc := diameter32_collision p q r s hp hpq hqr hrs hs32
    apply hnocol
    simpa [z, ht] using hc

theorem seven_lower35 : 35 ≤ a 7 := by
  refine le_csInf ⟨75, {1, 3, 13, 16, 51, 71, 75}, by decide, by decide, witness_seven⟩ ?_
  intro m ⟨S, hc, hb, hg⟩
  by_contra hn
  have hsub : S ⊆ Finset.Icc 1 34 := by
    intro x hx
    have hxbound := hb x hx
    simp only [Finset.mem_Icc]
    omega
  exact no_seven_below35 S hc hsub hg


theorem seven_bound_from_remaining35
    (h : ∀ m : ℕ, 35 ≤ m → m ≤ 63 → ∀ S : Finset ℕ,
      S.card = 7 → (∀ x ∈ S, 0 < x ∧ x ≤ m) → ¬ hasDistinctMeans S) :
    64 ≤ a 7 := by
  refine le_csInf ⟨75, {1, 3, 13, 16, 51, 71, 75}, by decide, by decide, witness_seven⟩ ?_
  intro m ⟨S, hc, hb, hg⟩
  by_contra hn
  have ha : a 7 ≤ m := Nat.sInf_le ⟨S, hc, hb, hg⟩
  exact h m (by have := seven_lower35; omega) (by omega) S hc hb hg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
lemma eight_witness_1 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powersetCard 1,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
lemma eight_witness_2 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powersetCard 2,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
lemma eight_witness_3 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powersetCard 3,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
lemma eight_witness_4 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powersetCard 4,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
lemma eight_witness_5 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powersetCard 5,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
lemma eight_witness_6 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powersetCard 6,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
lemma eight_witness_7 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powersetCard 7,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000000 in
lemma eight_witness_8 : ∀ u ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powersetCard 8,
    ∀ v ∈ ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ).powerset.filter (fun t => t.Nonempty),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
lemma witness_eight : hasDistinctMeans ({1, 3, 13, 16, 51, 71, 75, 276} : Finset ℕ) := by
  intro u v hu hv hu0 hv0 heq
  have hup : 1 ≤ u.card := Finset.card_pos.mpr hu0
  have hub : u.card ≤ 8 := by
    have := Finset.card_le_card hu
    norm_num at this
    exact this
  have cases : u.card = 1 ∨ u.card = 2 ∨ u.card = 3 ∨ u.card = 4 ∨ u.card = 5 ∨ u.card = 6 ∨ u.card = 7 ∨ u.card = 8 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · exact eight_witness_1 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact eight_witness_2 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact eight_witness_3 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact eight_witness_4 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact eight_witness_5 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact eight_witness_6 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact eight_witness_7 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
  · exact eight_witness_8 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0]) heq
theorem eight_lower36 : 36 ≤ a 8 := by
  have h := a_succ_gt_of_exists 7
    ⟨276, {1, 3, 13, 16, 51, 71, 75, 276}, by decide, by decide, witness_eight⟩
  change a 7 + 1 ≤ a 8 at h
  have h7 := seven_lower35
  omega


theorem eight_bound_from_remaining
    (h : ∀ m : ℕ, 36 ≤ m → m ≤ 127 → ∀ S : Finset ℕ,
      S.card = 8 → (∀ x ∈ S, 0 < x ∧ x ≤ m) → ¬ hasDistinctMeans S) :
    128 ≤ a 8 := by
  refine le_csInf ⟨276, {1, 3, 13, 16, 51, 71, 75, 276}, by decide, by decide, witness_eight⟩ ?_
  intro m ⟨S, hc, hb, hg⟩
  by_contra hn
  have ha : a 8 ≤ m := Nat.sInf_le ⟨S, hc, hb, hg⟩
  exact h m (by have := eight_lower36; omega) (by omega) S hc hb hg


set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem diameter33_seven_certificate :
  let f : ℕ → ℕ → ℕ → ℕ → Bool := fun p q r s =>
    let t := 33
    (2 * p == q) ||
    (2 * r == q + s) ||
    (2 * s == r + t) ||
    (2 * r + 2 * s == 2 * q + 2 * t) ||
    (2 * q == p + r) ||
    (2 * p + 2 * q == 2 * r) ||
    (2 * p + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * p + 2 * s == 2 * t) ||
    (2 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * q == s) ||
    (2 * q + 2 * r == 2 * t) ||
    (4 * q + 2 * s == 2 * r + 2 * t) ||
    (2 * r == p + t) ||
    (2 * p + 4 * r == 2 * q + 2 * t) ||
    (4 * s == 2 * p + 2 * q + 2 * t) ||
    (4 * p + 2 * t == 2 * r + 2 * s) ||
    (2 * q + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * p + 2 * r == 2 * t) ||
    (2 * q + 2 * s == 2 * t) ||
    (2 * p + 2 * q == 2 * s) ||
    (2 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * q == r) ||
    (2 * r == q + t) ||
    (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
    (2 * p == r) ||
    (2 * r == p + s) ||
    (4 * r == 2 * p + 2 * q + 2 * s) ||
    (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
    (2 * q == p + s) ||
    (2 * s == q + t) ||
    (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * r) ||
    (4 * p + 2 * t == 2 * q + 2 * s) ||
    (2 * p + 4 * r == 2 * q + 2 * s) ||
    (4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * p + 2 * r == 2 * q + 2 * s) ||
    (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
    (2 * p + 4 * s == 2 * r + 2 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q == 2 * t) ||
    (2 * r + 2 * s == 2 * t) ||
    (2 * q == t) ||
    (2 * r == t) ||
    (2 * q == p + t) ||
    (2 * r == s) ||
    (4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * p + 2 * t == 2 * q + 2 * r) ||
    (2 * p == s) ||
    (2 * s == p + t) ||
    (4 * r == 2 * p + 2 * q + 2 * t) ||
    (4 * q + 2 * t == 2 * r + 2 * s) ||
    (2 * p + 4 * q == 2 * r + 2 * s) ||
    (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
    (2 * s == 2 * p + 2 * q + 2 * r) ||
    (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
    (4 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 4 * s) ||
    (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * q + 4 * r == 2 * s + 2 * t) ||
    (2 * q + 4 * r == 2 * p + 2 * t) ||
    (4 * q + 2 * r == 2 * s + 2 * t) ||
    (2 * p + 4 * r == 2 * s + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 3 * s) ||
    (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * r) ||
    (4 * p + 2 * r == 2 * q + 2 * t) ||
    (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * s) ||
    (2 * p == t) ||
    (2 * p + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 4 * s == 2 * r + 2 * t) ||
    (2 * s == t) ||
    (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * t) ||
    (4 * p + 2 * s == 2 * r + 2 * t) ||
    (3 * p + 3 * r == 2 * q + 2 * s) ||
    (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 3 * t) ||
    (2 * p + 2 * r + 2 * s == 3 * t) ||
    (s == 2 * p + 2 * r) ||
    (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * s == p + 3 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
    (4 * q == p + r + t) ||
    (4 * q == p + s + t) ||
    (3 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * t == 2 * p + 2 * r + 2 * s) ||
    (3 * q + t == 2 * p + 2 * s) ||
    (3 * q == r + t) ||
    (2 * p + 4 * q == 2 * s + 2 * t) ||
    (3 * r == q + t) ||
    (4 * r == p + s + t) ||
    (p + 4 * r == 3 * q + 3 * s) ||
    (p + 3 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 4 * t) ||
    (4 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * r + 2 * s == p + 3 * t) ||
    (3 * q == p + t) ||
    (3 * q == p + r + t) ||
    (2 * p + 4 * q == 2 * r + 2 * t) ||
    (3 * r == q + s) ||
    (2 * p + 2 * q + 2 * r == 3 * t) ||
    (3 * q + 3 * r == p + 4 * t) ||
    (3 * s == 2 * q + 2 * t) ||
    (3 * p + s == 2 * r) ||
    (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
    (4 * r + 2 * s == 2 * q + 2 * t) ||
    (r + s == 3 * p + 3 * q) ||
    (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
    (5 * q + r + s == 4 * p + 4 * t) ||
    (3 * p + 3 * q + 3 * r == 4 * s + t) ||
    (p + q + 5 * r + t == 4 * s) ||
    (3 * (r) == 1 * (p + q + s)) ||
    (3 * (q) == 1 * (p + r + s)) ||
    (3 * (r) == 1 * (p + q + t)) ||
    (4 * (0 + q + t) == 3 * (0 + p + r + t)) ||
    (4 * (0 + r + t) == 3 * (0 + q + s + t)) ||
    (3 * (p + s) == 2 * (0 + q + t)) ||
    (3 * (p + s) == 2 * (0 + r + t)) ||
    (3 * (q + t) == 2 * (0 + s + t)) ||
    (3 * (q) == 1 * (0 + r + s)) ||
    (3 * (q) == 1 * (0 + p + r)) ||
    (4 * (q + r + s) == 3 * (0 + r + s + t)) ||
    (4 * (p + q + r) == 3 * (0 + p + s + t)) ||
    (2 * (0 + p + q + r) == 4 * (0 + t)) ||
    (4 * (p + r + t) == 3 * (p + q + s + t)) ||
    (3 * (p + s) == 2 * (p + r + t)) ||
    (4 * (r) == 1 * (p + q + s + t)) ||
    (3 * (p + s) == 2 * (0 + q + s)) ||
    (4 * (0 + t) == 2 * (q + r + s + t)) ||
    (3 * (0 + s) == 2 * (0 + r + t)) ||
    (4 * (p + q + r) == 3 * (0 + p + q + t)) ||
    (3 * (q + r) == 2 * (0 + p + s)) ||
    (3 * (p + t) == 2 * (0 + r + t)) ||
    (3 * (0 + r) == 2 * (0 + p + t)) ||
    (4 * (p + q + s) == 3 * (0 + q + r + t)) ||
    (4 * (p + r + s) == 3 * (0 + q + r + t)) ||
    (4 * (p + q + t) == 3 * (0 + p + s + t)) ||
    (3 * (q + r) == 2 * (p + q + t)) ||
    (2 * (0 + q + r) == 3 * (0 + s)) ||
    (3 * (q + s) == 2 * (0 + s + t)) ||
    (4 * (p + r + s) == 3 * (p + q + s + t)) ||
    (5 * (0 + s) == 2 * (0 + p + q + r + t)) ||
    (2 * (q + r + s) == 3 * (0 + t)) ||
    (3 * (0 + s) == 2 * (p + q + t)) ||
    (4 * (q + s) == 2 * (0 + p + r + t)) ||
    (3 * (0 + r) == 2 * (0 + q + s)) ||
    (3 * (q + r) == 2 * (0 + r + s)) ||
    (4 * (p + q + s) == 3 * (0 + p + r + s)) ||
    (3 * (r) == 1 * (0 + p + t)) ||
    (3 * (q + t) == 2 * (p + r + t)) ||
    (2 * (0 + r + s) == 3 * (p + t)) ||
    (4 * (p + q) == 2 * (0 + q + r + s)) ||
    (3 * (p + q) == 2 * (0 + s + t)) ||
    (2 * (p + t) == 2 * (0 + 34)) ||
    (2 * (p + s) == 2 * (0 + 34)) ||
    (2 * (q + t) == 2 * (p + 34)) ||
    (4 * (q + 34) == 2 * (0 + r + t + 34)) ||
    (2 * (q + s) == 2 * (p + 34)) ||
    (2 * (s + t) == 2 * (r + 34)) ||
    (2 * (t) == 1 * (s + 34)) ||
    (4 * (0 + t) == 2 * (0 + p + s + 34)) ||
    (3 * (p + q + t) == 3 * (0 + r + 34)) ||
    (4 * (p + t) == 2 * (0 + q + r + 34)) ||
    (3 * (0 + s + t) == 3 * (p + r + 34)) ||
    (4 * (r + s) == 2 * (p + q + r + t))
  ∀ p ∈ Finset.Icc 1 29, ∀ q ∈ Finset.Icc (p+1) 30, ∀ r ∈ Finset.Icc (q+1) 31,
    ∀ s ∈ Finset.Icc (r+1) 32, f p q r s = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma diameter33_seven_sound (p q r s : ℕ)
    (h : (let t := 33
    (2 * p == q) ||
    (2 * r == q + s) ||
    (2 * s == r + t) ||
    (2 * r + 2 * s == 2 * q + 2 * t) ||
    (2 * q == p + r) ||
    (2 * p + 2 * q == 2 * r) ||
    (2 * p + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * p + 2 * s == 2 * t) ||
    (2 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * q == s) ||
    (2 * q + 2 * r == 2 * t) ||
    (4 * q + 2 * s == 2 * r + 2 * t) ||
    (2 * r == p + t) ||
    (2 * p + 4 * r == 2 * q + 2 * t) ||
    (4 * s == 2 * p + 2 * q + 2 * t) ||
    (4 * p + 2 * t == 2 * r + 2 * s) ||
    (2 * q + 2 * r == 2 * s) ||
    (2 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * p + 2 * r == 2 * t) ||
    (2 * q + 2 * s == 2 * t) ||
    (2 * p + 2 * q == 2 * s) ||
    (2 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * q == r) ||
    (2 * r == q + t) ||
    (3 * r + 3 * s == 3 * p + 3 * q + 3 * t) ||
    (2 * p == r) ||
    (2 * r == p + s) ||
    (4 * r == 2 * p + 2 * q + 2 * s) ||
    (3 * p + 3 * q + 3 * s == 3 * r + 3 * t) ||
    (2 * q == p + s) ||
    (2 * s == q + t) ||
    (3 * p + 3 * r + 3 * s == 3 * q + 3 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * r) ||
    (4 * p + 2 * t == 2 * q + 2 * s) ||
    (2 * p + 4 * r == 2 * q + 2 * s) ||
    (4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * p + 2 * r == 2 * q + 2 * s) ||
    (2 * q + 4 * s == 2 * p + 2 * r + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * q + 2 * t == 2 * p + 2 * r + 2 * s) ||
    (2 * p + 4 * s == 2 * r + 2 * t) ||
    (4 * p + 2 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q == 2 * t) ||
    (2 * r + 2 * s == 2 * t) ||
    (2 * q == t) ||
    (2 * r == t) ||
    (2 * q == p + t) ||
    (2 * r == s) ||
    (4 * s == 2 * q + 2 * r + 2 * t) ||
    (4 * p + 2 * t == 2 * q + 2 * r) ||
    (2 * p == s) ||
    (2 * s == p + t) ||
    (4 * r == 2 * p + 2 * q + 2 * t) ||
    (4 * q + 2 * t == 2 * r + 2 * s) ||
    (2 * p + 4 * q == 2 * r + 2 * s) ||
    (4 * r + 2 * s == 2 * p + 2 * q + 2 * t) ||
    (2 * s == 2 * p + 2 * q + 2 * r) ||
    (2 * q + 2 * r + 2 * s == 2 * p + 4 * t) ||
    (4 * q + 2 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 4 * s) ||
    (4 * p + 2 * t == 2 * q + 2 * r + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * t) ||
    (2 * q + 4 * r == 2 * s + 2 * t) ||
    (2 * q + 4 * r == 2 * p + 2 * t) ||
    (4 * q + 2 * r == 2 * s + 2 * t) ||
    (2 * p + 4 * r == 2 * s + 2 * t) ||
    (4 * q + 2 * s == 2 * p + 2 * t) ||
    (2 * p + 2 * q + 2 * r == 3 * s) ||
    (3 * p + 3 * q + 3 * r == 3 * s + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * r) ||
    (4 * p + 2 * r == 2 * q + 2 * t) ||
    (3 * q + 3 * r + 3 * s == 3 * p + 3 * t) ||
    (2 * t == 2 * p + 2 * q + 2 * s) ||
    (2 * p == t) ||
    (2 * p + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * t) ||
    (2 * q + 4 * s == 2 * r + 2 * t) ||
    (2 * s == t) ||
    (4 * p + 4 * s == 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * r + 2 * s == 3 * p + 3 * t) ||
    (2 * p + 4 * s == 2 * q + 2 * t) ||
    (4 * p + 2 * s == 2 * r + 2 * t) ||
    (3 * p + 3 * r == 2 * q + 2 * s) ||
    (3 * q + 3 * s == 2 * p + 2 * r + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 3 * t) ||
    (2 * p + 2 * r + 2 * s == 3 * t) ||
    (s == 2 * p + 2 * r) ||
    (4 * s == 2 * p + 2 * q + 2 * r + 2 * t) ||
    (2 * q + 2 * s == p + 3 * t) ||
    (2 * q + 2 * r + 2 * s == 4 * p + 4 * t) ||
    (4 * q == p + r + t) ||
    (4 * q == p + s + t) ||
    (3 * r == 2 * p + 2 * s) ||
    (2 * q + 4 * r == 2 * p + 2 * s) ||
    (4 * q + 2 * r == 2 * p + 2 * s + 2 * t) ||
    (2 * t == 2 * p + 2 * r + 2 * s) ||
    (3 * q + t == 2 * p + 2 * s) ||
    (3 * q == r + t) ||
    (2 * p + 4 * q == 2 * s + 2 * t) ||
    (3 * r == q + t) ||
    (4 * r == p + s + t) ||
    (p + 4 * r == 3 * q + 3 * s) ||
    (p + 3 * s == 2 * q + 2 * t) ||
    (2 * p + 2 * q + 2 * s == 4 * t) ||
    (4 * r + 2 * s == 2 * p + 2 * t) ||
    (2 * r + 2 * s == p + 3 * t) ||
    (3 * q == p + t) ||
    (3 * q == p + r + t) ||
    (2 * p + 4 * q == 2 * r + 2 * t) ||
    (3 * r == q + s) ||
    (2 * p + 2 * q + 2 * r == 3 * t) ||
    (3 * q + 3 * r == p + 4 * t) ||
    (3 * s == 2 * q + 2 * t) ||
    (3 * p + s == 2 * r) ||
    (4 * q + 4 * s == 3 * p + 3 * r + 3 * t) ||
    (4 * r + 2 * s == 2 * q + 2 * t) ||
    (r + s == 3 * p + 3 * q) ||
    (3 * q + 3 * r + 3 * s == 4 * p + 4 * t) ||
    (5 * q + r + s == 4 * p + 4 * t) ||
    (3 * p + 3 * q + 3 * r == 4 * s + t) ||
    (p + q + 5 * r + t == 4 * s) ||
    (3 * (r) == 1 * (p + q + s)) ||
    (3 * (q) == 1 * (p + r + s)) ||
    (3 * (r) == 1 * (p + q + t)) ||
    (4 * (0 + q + t) == 3 * (0 + p + r + t)) ||
    (4 * (0 + r + t) == 3 * (0 + q + s + t)) ||
    (3 * (p + s) == 2 * (0 + q + t)) ||
    (3 * (p + s) == 2 * (0 + r + t)) ||
    (3 * (q + t) == 2 * (0 + s + t)) ||
    (3 * (q) == 1 * (0 + r + s)) ||
    (3 * (q) == 1 * (0 + p + r)) ||
    (4 * (q + r + s) == 3 * (0 + r + s + t)) ||
    (4 * (p + q + r) == 3 * (0 + p + s + t)) ||
    (2 * (0 + p + q + r) == 4 * (0 + t)) ||
    (4 * (p + r + t) == 3 * (p + q + s + t)) ||
    (3 * (p + s) == 2 * (p + r + t)) ||
    (4 * (r) == 1 * (p + q + s + t)) ||
    (3 * (p + s) == 2 * (0 + q + s)) ||
    (4 * (0 + t) == 2 * (q + r + s + t)) ||
    (3 * (0 + s) == 2 * (0 + r + t)) ||
    (4 * (p + q + r) == 3 * (0 + p + q + t)) ||
    (3 * (q + r) == 2 * (0 + p + s)) ||
    (3 * (p + t) == 2 * (0 + r + t)) ||
    (3 * (0 + r) == 2 * (0 + p + t)) ||
    (4 * (p + q + s) == 3 * (0 + q + r + t)) ||
    (4 * (p + r + s) == 3 * (0 + q + r + t)) ||
    (4 * (p + q + t) == 3 * (0 + p + s + t)) ||
    (3 * (q + r) == 2 * (p + q + t)) ||
    (2 * (0 + q + r) == 3 * (0 + s)) ||
    (3 * (q + s) == 2 * (0 + s + t)) ||
    (4 * (p + r + s) == 3 * (p + q + s + t)) ||
    (5 * (0 + s) == 2 * (0 + p + q + r + t)) ||
    (2 * (q + r + s) == 3 * (0 + t)) ||
    (3 * (0 + s) == 2 * (p + q + t)) ||
    (4 * (q + s) == 2 * (0 + p + r + t)) ||
    (3 * (0 + r) == 2 * (0 + q + s)) ||
    (3 * (q + r) == 2 * (0 + r + s)) ||
    (4 * (p + q + s) == 3 * (0 + p + r + s)) ||
    (3 * (r) == 1 * (0 + p + t)) ||
    (3 * (q + t) == 2 * (p + r + t)) ||
    (2 * (0 + r + s) == 3 * (p + t)) ||
    (4 * (p + q) == 2 * (0 + q + r + s)) ||
    (3 * (p + q) == 2 * (0 + s + t)) ||
    (2 * (p + t) == 2 * (0 + 34)) ||
    (2 * (p + s) == 2 * (0 + 34)) ||
    (2 * (q + t) == 2 * (p + 34)) ||
    (4 * (q + 34) == 2 * (0 + r + t + 34)) ||
    (2 * (q + s) == 2 * (p + 34)) ||
    (2 * (s + t) == 2 * (r + 34)) ||
    (2 * (t) == 1 * (s + 34)) ||
    (4 * (0 + t) == 2 * (0 + p + s + 34)) ||
    (3 * (p + q + t) == 3 * (0 + r + 34)) ||
    (4 * (p + t) == 2 * (0 + q + r + 34)) ||
    (3 * (0 + s + t) == 3 * (p + r + 34)) ||
    (4 * (r + s) == 2 * (p + q + r + t))) = true) :
    let z : Fin 7 → ℕ := fun i =>
      if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else if i = 5 then 33 else 34
    ∃ u v : Finset (Fin 7), u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ i ∈ u, z i) * v.card = (∑ i ∈ v, z i) * u.card := by
  dsimp only at h ⊢
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · refine ⟨{1}, {0, 2}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{4}, {3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {1, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3, 4}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1}, {0, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 4}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{4}, {2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 4}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 5}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 5}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {1, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {2, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 5}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3, 4}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 5}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3}, {0, 1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 5}, {1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 5}, {1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 3}, {0, 1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 2, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 2, 3}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3, 4}, {1, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 3, 4}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 3, 4}, {0, 1, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3, 5}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3, 5}, {0, 1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {1, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 5}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3, 5}, {0, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 5}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2}, {0, 1, 3}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3, 4}, {0, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 1, 2, 3}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 5}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 5}, {2, 3, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 3}, {0, 1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 1, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {0, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 4}, {0, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 5}, {0, 1, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 2, 3}, {0, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 3, 4}, {1, 2, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {0, 1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3, 4}, {0, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4}, {1, 2, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {0, 1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3}, {0, 2, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 3}, {0, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 4}, {0, 1, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3}, {0, 1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 5}, {1, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 3, 4}, {1, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 2, 3, 4}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2}, {0, 4, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {0, 6}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 4}, {0, 6}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 5}, {1, 6}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 6}, {0, 3, 5, 6}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{2, 4}, {1, 6}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{4, 5}, {3, 6}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{5}, {4, 6}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 5}, {0, 1, 4, 6}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 2, 5}, {0, 3, 6}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{1, 5}, {0, 2, 3, 6}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{0, 4, 5}, {1, 3, 6}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega
  · refine ⟨{3, 4}, {1, 2, 3, 5}, by decide, by decide, by decide, ?_⟩
    simp [Finset.sum_insert, Finset.card_insert_of_notMem]
    omega


theorem diameter33_seven_collision (p q r s : ℕ)
    (h01 : 0 < p) (h12 : p < q) (h23 : q < r) (h34 : r < s) (h45 : s < 33) :
    let z : Fin 7 → ℕ := fun i =>
      if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else if i = 5 then 33 else 34
    ∃ u v : Finset (Fin 7), u.Nonempty ∧ v.Nonempty ∧ u ≠ v ∧
      (∑ i ∈ u, z i) * v.card = (∑ i ∈ v, z i) * u.card := by
  apply diameter33_seven_sound
  exact diameter33_seven_certificate p (by simp only [Finset.mem_Icc]; omega)
    q (by simp only [Finset.mem_Icc]; omega)
    r (by simp only [Finset.mem_Icc]; omega)
    s (by simp only [Finset.mem_Icc]; omega)


lemma all_no_collision (S : Finset ℕ) (hg : hasDistinctMeans S)
    (e : Fin 7 ↪ ℕ) (he : ∀ i, e i ∈ S) (base : ℕ) (z : Fin 7 → ℕ)
    (hz : ∀ i, e i = base + z i) :
    ¬ ∃ u w : Finset (Fin 7), u.Nonempty ∧ w.Nonempty ∧ u ≠ w ∧
      (∑ i ∈ u, z i) * w.card = (∑ i ∈ w, z i) * u.card := by
  rintro ⟨u, w, hu, hw, hne, heq⟩
  have hsum (a : Finset (Fin 7)) :
      (∑ x ∈ a.map e, x) = a.card * base + ∑ i ∈ a, z i := by
    rw [Finset.sum_map]
    calc
      _ = ∑ i ∈ a, (base + z i) := Finset.sum_congr rfl (fun i _ => hz i)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hset (a : Finset (Fin 7)) : a.map e ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact he i
  apply hne
  apply Finset.map_injective e
  apply hg (u.map e) (w.map e) (hset u) (hset w)
    (Finset.map_nonempty.mpr hu) (Finset.map_nonempty.mpr hw)
  rw [hsum, hsum, Finset.card_map, Finset.card_map, Nat.add_mul, Nat.add_mul, heq]
  have hbase : u.card * base * w.card = w.card * base * u.card := by ac_rfl
  rw [hbase]

theorem no_seven_below36 (S : Finset ℕ) (hc : S.card = 7)
    (hb : S ⊆ Finset.Icc 1 35) : ¬ hasDistinctMeans S := by
  intro hg
  let e := S.orderEmbOfFin hc
  let v : Fin 7 → ℕ := e
  have hmem (i : Fin 7) : v i ∈ S := S.orderEmbOfFin_mem hc i
  have h01 : v 0 < v 1 := e.strictMono (by decide)
  have h12 : v 1 < v 2 := e.strictMono (by decide)
  have h23 : v 2 < v 3 := e.strictMono (by decide)
  have h34 : v 3 < v 4 := e.strictMono (by decide)
  have h45 : v 4 < v 5 := e.strictMono (by decide)
  have h56 : v 5 < v 6 := e.strictMono (by decide)
  have hlo : 1 ≤ v 0 := (Finset.mem_Icc.mp (hb (hmem 0))).1
  have hhi : v 6 ≤ 35 := (Finset.mem_Icc.mp (hb (hmem 6))).2
  let e6 : Fin 6 ↪ ℕ := (Fin.castLEEmb (by decide : 6 ≤ 7)).trans e.toEmbedding
  let T : Finset ℕ := Finset.univ.map e6
  have hTcard : T.card = 6 := by simp [T]
  have hTsub : T ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact hmem ⟨i.val, by omega⟩
  have hTgood : hasDistinctMeans T := by
    intro u w hu hw hu0 hw0 heq
    exact hg u w (hu.trans hTsub) (hw.trans hTsub) hu0 hw0 heq
  have hTlow (x : ℕ) (hx : x ∈ T) : v 0 ≤ x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    fin_cases i <;> simp [e6, v, e, Fin.castLEEmb]
  have hThigh (x : ℕ) (hx : x ∈ T) : x ≤ v 5 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    fin_cases i <;> simp [e6, v, e, Fin.castLEEmb]
  let eT := T.orderEmbOfFin hTcard
  have hTlo : v 0 ≤ eT 0 := hTlow _ (T.orderEmbOfFin_mem hTcard 0)
  have hThi : eT 5 ≤ v 5 := hThigh _ (T.orderEmbOfFin_mem hTcard 5)
  have hTd := six_diameter T hTcard hTgood
  change eT 0 + 31 ≤ eT 5 at hTd
  have hmax (x : ℕ) (hx : x ∈ S) : x ≤ v 6 := by
    have hxrange : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, hi⟩ := hxrange
    have hle : i ≤ (6 : Fin 7) := by omega
    have hmono := e.monotone hle
    change v i ≤ v 6 at hmono
    change v i = x at hi
    omega
  have ha : a 7 ≤ v 6 := Nat.sInf_le ⟨S, hc, (by
    intro x hx
    exact ⟨(Finset.mem_Icc.mp (hb hx)).1, hmax x hx⟩), hg⟩
  have hv6 : v 6 = 35 := by have := seven_lower35; omega
  have hdiam : v 0 + 31 ≤ v 5 := by omega
  have hsmall : v 5 ≤ v 0 + 33 := by omega
  let p := v 1 - v 0
  let q := v 2 - v 0
  let r := v 3 - v 0
  let s := v 4 - v 0
  let t := v 5 - v 0
  have hp : 0 < p := by dsimp [p]; omega
  have hpq : p < q := by dsimp [p, q]; omega
  have hqr : q < r := by dsimp [q, r]; omega
  have hrs : r < s := by dsimp [r, s]; omega
  have hst : s < t := by dsimp [s, t]; omega
  have ht31 : t = 31 ∨ t = 32 ∨ t = 33 := by dsimp [t]; omega
  let z : Fin 6 → ℕ := fun i =>
    if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else t
  have hz (i : Fin 6) : e6 i = v 0 + z i := by
    change v ⟨i.val, by omega⟩ = v 0 + z i
    fin_cases i <;> simp [z, p, q, r, s, t] <;> omega
  have he (i : Fin 6) : e6 i ∈ S := hmem ⟨i.val, by omega⟩
  have hnocol := prefix_no_collision S hg e6 he (v 0) z hz
  rcases ht31 with ht | ht
  · have hs31 : s < 31 := by omega
    rcases diameter31_classification p q r s hp hpq hqr hrs hs31 with hc | hf | hs
    · apply hnocol
      simpa [z, ht] using hc
    · obtain ⟨hp1, hq3, hr7, hs15⟩ := hf
      have hv1r : v 1 = v 0 + 1 := by dsimp [p] at hp1; omega
      have hv2r : v 2 = v 0 + 3 := by dsimp [q] at hq3; omega
      have hv5r : v 5 = v 0 + 31 := by dsimp [t] at ht; omega
      by_cases hbase : v 0 = 1
      · have hv0 : v 0 = 1 := hbase
        have hv2 : v 2 = 4 := by omega
        have hv5 : v 5 = 32 := by omega
        have hm1 : 1 ∈ S := hv0 ▸ hmem 0
        have hm4 : 4 ∈ S := hv2 ▸ hmem 2
        have hm32 : 32 ∈ S := hv5 ▸ hmem 5
        have hm35 : 35 ∈ S := hv6 ▸ hmem 6
        have heq := hg {4, 32} {1, 35} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by decide) (by decide) (by decide)
        exact (by decide : ({4, 32} : Finset ℕ) ≠ {1, 35}) heq
      · by_cases hbase2 : v 0 = 2
        · have hv0 : v 0 = 2 := hbase2
          have hv1 : v 1 = 3 := by omega
          have hv2 : v 2 = 5 := by omega
          have hv5 : v 5 = 33 := by omega
          have hm2 : 2 ∈ S := hv0 ▸ hmem 0
          have hm3 : 3 ∈ S := hv1 ▸ hmem 1
          have hm5 : 5 ∈ S := hv2 ▸ hmem 2
          have hm33 : 33 ∈ S := hv5 ▸ hmem 5
          have hm35 : 35 ∈ S := hv6 ▸ hmem 6
          have heq := hg {5, 33} {3, 35} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by decide) (by decide) (by decide)
          exact (by decide : ({5, 33} : Finset ℕ) ≠ {3, 35}) heq
        · have hv0 : v 0 = 3 := by omega
          have hv1 : v 1 = 4 := by omega
          have hv5 : v 5 = 34 := by omega
          have hm3 : 3 ∈ S := hv0 ▸ hmem 0
          have hm4 : 4 ∈ S := hv1 ▸ hmem 1
          have hm34 : 34 ∈ S := hv5 ▸ hmem 5
          have hm35 : 35 ∈ S := hv6 ▸ hmem 6
          have heq := hg {4, 34} {3, 35} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by decide) (by decide) (by decide)
          exact (by decide : ({4, 34} : Finset ℕ) ≠ {3, 35}) heq
    · obtain ⟨hp16, hq24, hr28, hs30⟩ := hs
      have hv1r : v 1 = v 0 + 16 := by dsimp [p] at hp16; omega
      have hv2r : v 2 = v 0 + 24 := by dsimp [q] at hq24; omega
      have hv3r : v 3 = v 0 + 28 := by dsimp [r] at hr28; omega
      have hv4r : v 4 = v 0 + 30 := by dsimp [s] at hs30; omega
      have hv5r : v 5 = v 0 + 31 := by dsimp [t] at ht; omega
      by_cases hbase : v 0 = 1
      · have hv0 : v 0 = 1 := hbase
        have hv1 : v 1 = 17 := by omega
        have hv2 : v 2 = 25 := by omega
        have hv3 : v 3 = 29 := by omega
        have hm1 : 1 ∈ S := hv0 ▸ hmem 0
        have hm17 : 17 ∈ S := hv1 ▸ hmem 1
        have hm25 : 25 ∈ S := hv2 ▸ hmem 2
        have hm29 : 29 ∈ S := hv3 ▸ hmem 3
        have hm35 : 35 ∈ S := hv6 ▸ hmem 6
        have heq := hg {1, 17, 25, 29} {1, 35} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by decide) (by decide) (by decide)
        exact (by decide : ({1, 17, 25, 29} : Finset ℕ) ≠ {1, 35}) heq
      · by_cases hbase2 : v 0 = 2
        · have hv0 : v 0 = 2 := hbase2
          have hv1 : v 1 = 18 := by omega
          have hv2 : v 2 = 26 := by omega
          have hv3 : v 3 = 30 := by omega
          have hv4 : v 4 = 32 := by omega
          have hm2 : 2 ∈ S := hv0 ▸ hmem 0
          have hm18 : 18 ∈ S := hv1 ▸ hmem 1
          have hm26 : 26 ∈ S := hv2 ▸ hmem 2
          have hm30 : 30 ∈ S := hv3 ▸ hmem 3
          have hm32 : 32 ∈ S := hv4 ▸ hmem 4
          have hm35 : 35 ∈ S := hv6 ▸ hmem 6
          have heq := hg {18, 26, 30, 32} {18, 35} (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by decide) (by decide) (by decide)
          exact (by decide : ({18, 26, 30, 32} : Finset ℕ) ≠ {18, 35}) heq
        · have hv0 : v 0 = 3 := by omega
          have hv1 : v 1 = 19 := by omega
          have hm3 : 3 ∈ S := hv0 ▸ hmem 0
          have hm19 : 19 ∈ S := hv1 ▸ hmem 1
          have hm35 : 35 ∈ S := hv6 ▸ hmem 6
          have heq := hg {19} {3, 35} (by intro x hx; simp only [Finset.mem_singleton] at hx; subst x; assumption) (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption) (by decide) (by decide) (by decide)
          exact (by decide : ({19} : Finset ℕ) ≠ {3, 35}) heq
  · rcases ht with ht | ht
    · have hs32 : s < 32 := by omega
      have hc := diameter32_collision p q r s hp hpq hqr hrs hs32
      apply hnocol
      simpa [z, ht] using hc
    · have hs33 : s < 33 := by omega
      have hv0 : v 0 = 1 := by dsimp [t] at ht; omega
      have hv5 : v 5 = 34 := by dsimp [t] at ht; omega
      let z7 : Fin 7 → ℕ := fun i =>
        if i = 0 then 0 else if i = 1 then p else if i = 2 then q else if i = 3 then r else if i = 4 then s else if i = 5 then 33 else 34
      have hz7 (i : Fin 7) : e.toEmbedding i = v 0 + z7 i := by
        change v i = v 0 + z7 i
        fin_cases i <;> simp [z7, p, q, r, s] <;> omega
      have hc := diameter33_seven_collision p q r s hp hpq hqr hrs hs33
      apply all_no_collision S hg e.toEmbedding hmem (v 0) z7 hz7
      simpa [z7] using hc


theorem seven_lower36 : 36 ≤ a 7 := by
  refine le_csInf ⟨75, {1, 3, 13, 16, 51, 71, 75}, by decide, by decide, witness_seven⟩ ?_
  intro m ⟨S, hc, hb, hg⟩
  by_contra hn
  have hsub : S ⊆ Finset.Icc 1 35 := by
    intro x hx
    have hxbound := hb x hx
    simp only [Finset.mem_Icc]
    omega
  exact no_seven_below36 S hc hsub hg

theorem eight_lower37 : 37 ≤ a 8 := by
  have h := a_succ_gt_of_exists 7
    ⟨276, {1, 3, 13, 16, 51, 71, 75, 276}, by decide, by decide, witness_eight⟩
  change a 7 + 1 ≤ a 8 at h
  have h7 := seven_lower36
  omega


theorem seven_bound_from_remaining36
    (h : ∀ m : ℕ, 36 ≤ m → m ≤ 63 → ∀ S : Finset ℕ,
      S.card = 7 → (∀ x ∈ S, 0 < x ∧ x ≤ m) → ¬ hasDistinctMeans S) :
    64 ≤ a 7 := by
  refine le_csInf ⟨75, {1, 3, 13, 16, 51, 71, 75}, by decide, by decide, witness_seven⟩ ?_
  intro m ⟨S, hc, hb, hg⟩
  by_contra hn
  have ha : a 7 ≤ m := Nat.sInf_le ⟨S, hc, hb, hg⟩
  exact h m (by have := seven_lower36; omega) (by omega) S hc hb hg

theorem eight_bound_from_remaining37
    (h : ∀ m : ℕ, 37 ≤ m → m ≤ 127 → ∀ S : Finset ℕ,
      S.card = 8 → (∀ x ∈ S, 0 < x ∧ x ≤ m) → ¬ hasDistinctMeans S) :
    128 ≤ a 8 := by
  refine le_csInf ⟨276, {1, 3, 13, 16, 51, 71, 75, 276}, by decide, by decide, witness_eight⟩ ?_
  intro m ⟨S, hc, hb, hg⟩
  by_contra hn
  have ha : a 8 ≤ m := Nat.sInf_le ⟨S, hc, hb, hg⟩
  exact h m (by have := eight_lower37; omega) (by omega) S hc hb hg


theorem eight_lower65_of_seven (h7 : 64 ≤ a 7) : 65 ≤ a 8 := by
  have h := a_succ_gt_of_exists 7
    ⟨276, {1, 3, 13, 16, 51, 71, 75, 276}, by decide, by decide, witness_eight⟩
  change a 7 + 1 ≤ a 8 at h
  omega

theorem eight_target_from_seven (h7 : 64 ≤ a 7)
    (h : ∀ m : ℕ, 65 ≤ m → m ≤ 127 → ∀ S : Finset ℕ,
      S.card = 8 → (∀ x ∈ S, 0 < x ∧ x ≤ m) → ¬ hasDistinctMeans S) :
    128 ≤ a 8 := by
  refine le_csInf ⟨276, {1, 3, 13, 16, 51, 71, 75, 276}, by decide, by decide, witness_eight⟩ ?_
  intro m ⟨S, hc, hb, hg⟩
  by_contra hn
  have ha : a 8 ≤ m := Nat.sInf_le ⟨S, hc, hb, hg⟩
  have h8 := eight_lower65_of_seven h7
  exact h m (by omega) (by omega) S hc hb hg



theorem means_of_translate (T : Finset ℕ) (d : ℕ)
    (hg : hasDistinctMeans (T.map ((⟨fun x => x + d, fun _ _ h => Nat.add_right_cancel h⟩ : ℕ ↪ ℕ)))) : hasDistinctMeans T := by
  intro u v hu hv hu0 hv0 heq
  let e := (⟨fun x => x + d, fun _ _ h => Nat.add_right_cancel h⟩ : ℕ ↪ ℕ)
  have hset (a : Finset ℕ) (ha : a ⊆ T) : a.map e ⊆ T.map e := by
    exact Finset.map_subset_map.mpr ha
  have hsum (a : Finset ℕ) : (∑ x ∈ a.map e, x) = (∑ x ∈ a, x) + a.card * d := by
    rw [Finset.sum_map]
    have heval (x : ℕ) : e x = x + d := rfl
    simp_rw [heval]
    simp [Finset.sum_add_distrib]
  have he : u.map e = v.map e := hg (u.map e) (v.map e) (hset u hu) (hset v hv)
    (Finset.map_nonempty.mpr hu0) (Finset.map_nonempty.mpr hv0) (by
      rw [hsum, hsum, Finset.card_map, Finset.card_map, Nat.add_mul, Nat.add_mul, heq]
      have hbase : u.card * d * v.card = v.card * d * u.card := by ac_rfl
      rw [hbase])
  exact Finset.map_injective e he

theorem normalize_min_one (S : Finset ℕ) (hn : S.Nonempty)
    (hp : ∀ x ∈ S, 0 < x) (hg : hasDistinctMeans S) (m : ℕ)
    (hm : ∀ x ∈ S, x ≤ m) :
    ∃ T : Finset ℕ, T.card = S.card ∧ 1 ∈ T ∧
      (∀ x ∈ T, 0 < x ∧ x ≤ m) ∧ hasDistinctMeans T := by
  let d := S.min' hn - 1
  have hmin : 1 ≤ S.min' hn := hp _ (Finset.min'_mem S hn)
  have hle (x : ℕ) (hx : x ∈ S) : d ≤ x := by
    have := S.min'_le x hx
    dsimp [d]
    omega
  let T := S.image (fun x => x - d)
  have hcard : T.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy heq
    change x - d = y - d at heq
    have hxle := hle x hx
    have hyle := hle y hy
    omega
  have hone : 1 ∈ T := by
    apply Finset.mem_image.mpr
    refine ⟨S.min' hn, Finset.min'_mem S hn, ?_⟩
    dsimp [d]
    omega
  have hbound : ∀ x ∈ T, 0 < x ∧ x ≤ m := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hminle := S.min'_le y hy
    have hym := hm y hy
    dsimp [d]
    omega
  let e : ℕ ↪ ℕ := ⟨fun x => x + d, fun _ _ h => Nat.add_right_cancel h⟩
  have hmap : T.map e = S := by
    rw [Finset.map_eq_image]
    change (S.image (fun x => x - d)).image (fun x => x + d) = S
    rw [Finset.image_image]
    calc
      _ = S.image id := Finset.image_congr (by
        intro x hx
        dsimp
        exact Nat.sub_add_cancel (hle x hx))
      _ = S := Finset.image_id
  refine ⟨T, hcard, hone, hbound, ?_⟩
  apply means_of_translate T d
  change hasDistinctMeans (T.map e)
  rw [hmap]
  exact hg



theorem discharge_normalized (n lo hi : ℕ) (hn : 0 < n)
    (h : ∀ m : ℕ, lo ≤ m → m ≤ hi → ∀ S : Finset ℕ,
      S.card = n → 1 ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) → ¬ hasDistinctMeans S) :
    ∀ m : ℕ, lo ≤ m → m ≤ hi → ∀ S : Finset ℕ,
      S.card = n → (∀ x ∈ S, 0 < x ∧ x ≤ m) → ¬ hasDistinctMeans S := by
  intro m hlo hhi S hc hb hg
  have hnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨T, htcard, htone, htbound, htgood⟩ :=
    normalize_min_one S hnonempty (by intro x hx; exact (hb x hx).1) hg m
      (by intro x hx; exact (hb x hx).2)
  apply h m hlo hhi T (by omega) htone htbound htgood



theorem discharge_normalized_max (n lo hi : ℕ) (hn : 0 < n) (hlower : lo ≤ a n)
    (h : ∀ m : ℕ, lo ≤ m → m ≤ hi → ∀ S : Finset ℕ,
      S.card = n → 1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) → ¬ hasDistinctMeans S) :
    ∀ m : ℕ, lo ≤ m → m ≤ hi → ∀ S : Finset ℕ,
      S.card = n → (∀ x ∈ S, 0 < x ∧ x ≤ m) → ¬ hasDistinctMeans S := by
  intro m hlo hhi S hc hb hg
  have hnonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨T, htcard, htone, htbound, htgood⟩ :=
    normalize_min_one S hnonempty (by intro x hx; exact (hb x hx).1) hg m
      (by intro x hx; exact (hb x hx).2)
  have htcard' : T.card = n := by omega
  have htn : T.Nonempty := Finset.card_pos.mp (by omega)
  let M := T.max' htn
  have hMmem : M ∈ T := Finset.max'_mem T htn
  have hMb : ∀ x ∈ T, 0 < x ∧ x ≤ M := by
    intro x hx
    exact ⟨(htbound x hx).1, Finset.le_max' T x hx⟩
  have ha : a n ≤ M := Nat.sInf_le ⟨T, htcard', hMb, htgood⟩
  have hMhi : M ≤ hi := by have := (htbound M hMmem).2; omega
  exact h M (by omega) hMhi T htcard' htone hMmem hMb htgood



theorem means_reflect (S : Finset ℕ) (m : ℕ)
    (hb : ∀ x ∈ S, 0 < x ∧ x ≤ m) (hg : hasDistinctMeans S) :
    hasDistinctMeans (S.image (fun x => m + 1 - x)) := by
  let f := fun x : ℕ => m + 1 - x
  let T := S.image f
  have hS (x : ℕ) (hx : x ∈ S) : 0 < x ∧ x ≤ m := hb x hx
  have hT (x : ℕ) (hx : x ∈ T) : 0 < x ∧ x ≤ m := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := hb y hy
    dsimp [f]
    omega
  have hinj (a : Finset ℕ) (ha : a ⊆ T) : Set.InjOn f ↑a := by
    intro x hx y hy heq
    have hx' := hT x (ha hx)
    have hy' := hT y (ha hy)
    dsimp [f] at heq
    omega
  have hback (a : Finset ℕ) (ha : a ⊆ T) : a.image f ⊆ S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (ha hy)
    subst y
    have hz' := hb z hz
    have hff : f (f z) = z := by dsimp [f]; omega
    rw [hff]
    exact hz
  have hcard (a : Finset ℕ) (ha : a ⊆ T) : (a.image f).card = a.card :=
    Finset.card_image_of_injOn (hinj a ha)
  have hsum (a : Finset ℕ) (ha : a ⊆ T) :
      (∑ x ∈ a.image f, x) + (∑ x ∈ a, x) = a.card * (m + 1) := by
    rw [Finset.sum_image (hinj a ha)]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ x ∈ a, (m + 1) := by
        apply Finset.sum_congr rfl
        intro x hx
        have := hT x (ha hx)
        dsimp [f]
        omega
      _ = _ := by simp
  intro u v hu hv hu0 hv0 heq
  have he : u.image f = v.image f := hg (u.image f) (v.image f) (hback u hu) (hback v hv)
    (Finset.image_nonempty.mpr hu0) (Finset.image_nonempty.mpr hv0) (by
      rw [hcard v hv, hcard u hu]
      have hu' := hsum u hu
      have hv' := hsum v hv
      have h1 := congrArg (fun z : ℕ => z * v.card) hu'
      have h2 := congrArg (fun z : ℕ => z * u.card) hv'
      nlinarith)
  apply Finset.Subset.antisymm
  · intro x hx
    have hfx : f x ∈ v.image f := he ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hfx
    have hx' := hT x (hu hx)
    have hy' := hT y (hv hy)
    dsimp [f] at hxy
    have : y = x := by omega
    simpa [this] using hy
  · intro x hx
    have hfx : f x ∈ u.image f := he.symm ▸ Finset.mem_image_of_mem f hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hfx
    have hx' := hT x (hv hx)
    have hy' := hT y (hu hy)
    dsimp [f] at hxy
    have : y = x := by omega
    simpa [this] using hy


theorem discharge_reflection (n lo hi : ℕ)
    (h : ∀ m : ℕ, lo ≤ m → m ≤ hi → ∀ S : Finset ℕ,
      S.card = n → 1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) →
      2 * (∑ x ∈ S, x) ≤ S.card * (m + 1) → ¬ hasDistinctMeans S) :
    ∀ m : ℕ, lo ≤ m → m ≤ hi → ∀ S : Finset ℕ,
      S.card = n → 1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) → ¬ hasDistinctMeans S := by
  intro m hlo hhi S hc h1 hm hb hg
  by_cases horient : 2 * (∑ x ∈ S, x) ≤ S.card * (m + 1)
  · exact h m hlo hhi S hc h1 hm hb horient hg
  · let f := fun x : ℕ => m + 1 - x
    let T := S.image f
    have hmpos : 1 ≤ m := (hb 1 h1).2
    have hinj : Set.InjOn f ↑S := by
      intro x hx y hy heq
      have hx' := hb x hx
      have hy' := hb y hy
      dsimp [f] at heq
      omega
    have hcard : T.card = S.card := Finset.card_image_of_injOn hinj
    have ht1 : 1 ∈ T := by
      apply Finset.mem_image.mpr
      exact ⟨m, hm, by dsimp [f]; omega⟩
    have htm : m ∈ T := by
      apply Finset.mem_image.mpr
      exact ⟨1, h1, by dsimp [f]⟩
    have htb : ∀ x ∈ T, 0 < x ∧ x ≤ m := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have := hb y hy
      dsimp [f]
      omega
    have htsum : (∑ x ∈ T, x) + (∑ x ∈ S, x) = S.card * (m + 1) := by
      change (∑ x ∈ S.image f, x) + (∑ x ∈ S, x) = _
      rw [Finset.sum_image hinj]
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ x ∈ S, (m + 1) := by
          apply Finset.sum_congr rfl
          intro x hx
          have := hb x hx
          dsimp [f]
          omega
        _ = _ := by simp
    have htorient : 2 * (∑ x ∈ T, x) ≤ T.card * (m + 1) := by
      rw [hcard]
      omega
    have htgood : hasDistinctMeans T := means_reflect S m hb hg
    exact h m hlo hhi T (by omega) ht1 htm htb htorient htgood



theorem discharge_small_subsets (n lo hi : ℕ)
    (h : ∀ m : ℕ, lo ≤ m → m ≤ hi → ∀ S : Finset ℕ,
      S.card = n → 1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) →
      2 * (∑ x ∈ S, x) ≤ S.card * (m + 1) →
      (∀ u v : Finset ℕ, u ⊆ S → v ⊆ S → u.Nonempty → v.Nonempty →
        u.card ≤ 4 → v.card ≤ 4 →
        (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v) →
      ¬ hasDistinctMeans S) :
    ∀ m : ℕ, lo ≤ m → m ≤ hi → ∀ S : Finset ℕ,
      S.card = n → 1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) →
      2 * (∑ x ∈ S, x) ≤ S.card * (m + 1) → ¬ hasDistinctMeans S := by
  intro m hlo hhi S hc h1 hm hb hs hg
  apply h m hlo hhi S hc h1 hm hb hs ?_ hg
  intro u v hu hv hu0 hv0 _ _ heq
  exact hg u v hu hv hu0 hv0 heq

theorem four_sieve_survivor_collision :
    ¬ hasDistinctMeans ({1, 2, 5, 13, 26, 55, 61} : Finset ℕ) := by
  intro h
  have he := h {1, 5, 13, 61} {1, 5, 13, 26, 55}
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ({1, 5, 13, 61} : Finset ℕ) ≠ {1, 5, 13, 26, 55}) he



theorem discharge_seven_unique
    (h : ∀ m : ℕ, 36 ≤ m → m ≤ 63 → ∀ S : Finset ℕ,
      S.card = 7 → 1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) →
      2 * (∑ x ∈ S, x) ≤ S.card * (m + 1) →
      (∀ u v : Finset ℕ, u ⊆ S → v ⊆ S → u.Nonempty → v.Nonempty →
        u.card ≤ 4 → v.card ≤ 4 →
        (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v) →
      S = {1, 2, 5, 13, 26, 55, 61}) :
    ∀ m : ℕ, 36 ≤ m → m ≤ 63 → ∀ S : Finset ℕ,
      S.card = 7 → 1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) →
      2 * (∑ x ∈ S, x) ≤ S.card * (m + 1) →
      (∀ u v : Finset ℕ, u ⊆ S → v ⊆ S → u.Nonempty → v.Nonempty →
        u.card ≤ 4 → v.card ≤ 4 →
        (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v) →
      ¬ hasDistinctMeans S := by
  intro m hlo hhi S hc h1 hm hb hs hsmall hg
  have he := h m hlo hhi S hc h1 hm hb hs hsmall
  rw [he] at hg
  exact four_sieve_survivor_collision hg


set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma survivor_small_1 : ∀ u ∈ ({1, 2, 5, 13, 26, 55, 61} : Finset ℕ).powersetCard 1,
    ∀ v ∈ ({1, 2, 5, 13, 26, 55, 61} : Finset ℕ).powerset.filter (fun t => t.Nonempty ∧ t.card ≤ 4),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma survivor_small_2 : ∀ u ∈ ({1, 2, 5, 13, 26, 55, 61} : Finset ℕ).powersetCard 2,
    ∀ v ∈ ({1, 2, 5, 13, 26, 55, 61} : Finset ℕ).powerset.filter (fun t => t.Nonempty ∧ t.card ≤ 4),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma survivor_small_3 : ∀ u ∈ ({1, 2, 5, 13, 26, 55, 61} : Finset ℕ).powersetCard 3,
    ∀ v ∈ ({1, 2, 5, 13, 26, 55, 61} : Finset ℕ).powerset.filter (fun t => t.Nonempty ∧ t.card ≤ 4),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
lemma survivor_small_4 : ∀ u ∈ ({1, 2, 5, 13, 26, 55, 61} : Finset ℕ).powersetCard 4,
    ∀ v ∈ ({1, 2, 5, 13, 26, 55, 61} : Finset ℕ).powerset.filter (fun t => t.Nonempty ∧ t.card ≤ 4),
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  decide +kernel
theorem survivor_passes_small :
    ∀ u v : Finset ℕ, u ⊆ ({1, 2, 5, 13, 26, 55, 61} : Finset ℕ) → v ⊆ ({1, 2, 5, 13, 26, 55, 61} : Finset ℕ) →
      u.Nonempty → v.Nonempty → u.card ≤ 4 → v.card ≤ 4 →
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v := by
  intro u v hu hv hu0 hv0 huc hvc heq
  have hup : 1 ≤ u.card := Finset.card_pos.mpr hu0
  have cases : u.card = 1 ∨ u.card = 2 ∨ u.card = 3 ∨ u.card = 4 := by omega
  rcases cases with h | h | h | h
  · exact survivor_small_1 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0, hvc]) heq
  · exact survivor_small_2 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0, hvc]) heq
  · exact survivor_small_3 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0, hvc]) heq
  · exact survivor_small_4 u (Finset.mem_powersetCard.mpr ⟨hu, h⟩) v (by simp [hv, hv0, hvc]) heq



set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem prefix_136_138_full (q r s t w : ℕ) (hq : q = 6 ∨ q = 7 ∨ q = 8 ∨ 20 ≤ q)
    (hr : q < r) (hrs : r < s) (hst : s < t) (htw : t < w) (hw : w ≤ 63) :
    ¬ (∀ u v : Finset ℕ, u ⊆ ({1, 3, q, r, s, t, w} : Finset ℕ) →
      v ⊆ ({1, 3, q, r, s, t, w} : Finset ℕ) → u.Nonempty → v.Nonempty →
      u.card ≤ 4 → v.card ≤ 4 →
      (∑ y ∈ u, y) * v.card = (∑ y ∈ v, y) * u.card → u = v) := by

  have testBit_insert_key (seen key j : ℕ) :
      (seen ||| (1 <<< key)).testBit j = (seen.testBit j || decide (key = j)) := by
    simp only [Nat.testBit_lor, Nat.one_shiftLeft, Nat.testBit_two_pow]

  have insert_key_contains (seen key : ℕ) :
      (seen ||| (1 <<< key)).testBit key = true := by
    rw [testBit_insert_key]
    simp

  have insert_key_preserves (seen key j : ℕ) (h : seen.testBit j = true) :
      (seen ||| (1 <<< key)).testBit j = true := by
    rw [testBit_insert_key, h]
    simp

  have insert_key_fresh (seen key j : ℕ) (h : seen.testBit j = false) (hne : key ≠ j) :
      (seen ||| (1 <<< key)).testBit j = false := by
    rw [testBit_insert_key, h]
    simp [hne]


  let addNew (x : Nat) (subs : List (Nat × Nat)) : Nat → List (Nat × Nat) → Option (Nat × List (Nat × Nat)) :=
    List.rec (fun seen acc => some (seen, acc))
      (fun p _ ih seen acc =>
        let sum := p.1
        let count := p.2
        if count == 4 then ih seen acc else
        let sum' := sum + x
        let n := count + 1
        let key := sum' * (12 / n)
        if seen.testBit key then none
        else ih (seen ||| (1 <<< key)) ((sum', n) :: acc)) subs
  let newKeys (x : Nat) (subs : List (Nat × Nat)) : List Nat :=
    subs.filterMap fun p =>
      if p.2 == 4 then none else some ((p.1 + x) * (12 / (p.2 + 1)))

  have addNew_complete (x : Nat) (subs : List (Nat × Nat)) :
      ∀ seen acc, (newKeys x subs).Nodup →
        (∀ k ∈ newKeys x subs, seen.testBit k = false) →
        ∃ out, addNew x subs seen acc = some out := by
    induction subs with
    | nil =>
        intro seen acc _ _
        exact ⟨(seen, acc), rfl⟩
    | cons p ps ih =>
        rcases p with ⟨sum, count⟩
        intro seen acc hnd hfresh
        by_cases hc : count = 4
        · subst count
          simp only [newKeys, List.filterMap_cons, beq_self_eq_true, ↓reduceIte] at hnd hfresh
          simpa [addNew] using ih seen acc hnd hfresh
        · have hcb : (count == 4) = false := by simp [hc]
          simp only [newKeys, List.filterMap_cons, hcb, Bool.false_eq_true, ↓reduceIte,
            List.nodup_cons] at hnd
          simp only [newKeys, List.filterMap_cons, hcb, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons] at hfresh
          let key := (sum + x) * (12 / (count + 1))
          have hkey : seen.testBit key = false := hfresh key (Or.inl rfl)
          have hfresh' : ∀ k ∈ newKeys x ps, (seen ||| (1 <<< key)).testBit k = false := by
            intro k hk
            have hfalse : seen.testBit k = false := hfresh k (Or.inr hk)
            have hnot : key ∉ newKeys x ps := hnd.1
            have hne : key ≠ k := by
              intro heq
              exact hnot (heq.symm ▸ hk)
            exact insert_key_fresh seen key k hfalse hne
          have htail : (newKeys x ps).Nodup := hnd.2
          obtain ⟨out, hout⟩ := ih (seen ||| (1 <<< key)) ((sum+x, count+1) :: acc) htail hfresh'
          refine ⟨out, ?_⟩
          simpa [addNew, hc, hcb, key, hkey] using hout


  have addNew_bits (x : ℕ) (subs : List (ℕ × ℕ)) :
      ∀ seen acc seen' acc', addNew x subs seen acc = some (seen', acc') →
        ∀ k, seen'.testBit k = (seen.testBit k || decide (k ∈ newKeys x subs)) := by
    induction subs with
    | nil =>
        intro seen acc seen' acc' h k
        simp only [addNew, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [newKeys]
    | cons p ps ih =>
        rcases p with ⟨sum, count⟩
        intro seen acc seen' acc' h k
        by_cases hc : count = 4
        · subst count
          have hrec : addNew x ps seen acc = some (seen', acc') := by simpa [addNew] using h
          have hkeys : newKeys x ((sum, 4) :: ps) = newKeys x ps := by simp [newKeys]
          rw [hkeys]
          exact ih seen acc seen' acc' hrec k
        · have hcb : (count == 4) = false := by simp [hc]
          let key := (sum + x) * (12 / (count + 1))
          by_cases hkey : seen.testBit key = true
          · simp [addNew, hc, key, hkey] at h
          · have hkey' : seen.testBit key = false := by cases hbit : seen.testBit key <;> simp_all
            have hrec : addNew x ps (seen ||| (1 <<< key)) ((sum+x, count+1) :: acc) = some (seen', acc') := by
              simpa [addNew, hc, hcb, key, hkey'] using h
            have hbits := ih (seen ||| (1 <<< key)) ((sum+x, count+1) :: acc) seen' acc' hrec k
            rw [testBit_insert_key] at hbits
            have hkeys : newKeys x ((sum, count) :: ps) = key :: newKeys x ps := by
              simp [newKeys, hc, key]
            rw [hkeys]
            simp only [List.mem_cons]
            by_cases heq : key = k
            · subst k
              simp at hbits ⊢
              exact hbits
            · have hne : k ≠ key := Ne.symm heq
              simp [heq, hne] at hbits ⊢
              exact hbits


  let newPairs (x : Nat) (subs : List (Nat × Nat)) : List (Nat × Nat) :=
    subs.filterMap fun p =>
      if p.2 == 4 then none else some (p.1 + x, p.2 + 1)

  have addNew_acc (x : ℕ) (subs : List (ℕ × ℕ)) :
      ∀ seen acc seen' acc', addNew x subs seen acc = some (seen', acc') →
        acc' = (newPairs x subs).reverse ++ acc := by
    induction subs with
    | nil =>
        intro seen acc seen' acc' h
        simp only [addNew, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [newPairs]
    | cons p ps ih =>
        rcases p with ⟨sum, count⟩
        intro seen acc seen' acc' h
        by_cases hc : count = 4
        · subst count
          have hrec : addNew x ps seen acc = some (seen', acc') := by simpa [addNew] using h
          have hkeys : newPairs x ((sum, 4) :: ps) = newPairs x ps := by simp [newPairs]
          rw [hkeys]
          exact ih seen acc seen' acc' hrec
        · have hcb : (count == 4) = false := by simp [hc]
          let key := (sum + x) * (12 / (count + 1))
          by_cases hkey : seen.testBit key = true
          · simp [addNew, hc, key, hkey] at h
          · have hkey' : seen.testBit key = false := by cases hbit : seen.testBit key <;> simp_all
            have hrec : addNew x ps (seen ||| (1 <<< key)) ((sum+x, count+1) :: acc) = some (seen', acc') := by
              simpa [addNew, hc, hcb, key, hkey'] using h
            have hacc := ih (seen ||| (1 <<< key)) ((sum+x, count+1) :: acc) seen' acc' hrec
            have hpairs : newPairs x ((sum, count) :: ps) = (sum+x, count+1) :: newPairs x ps := by
              simp [newPairs, hc]
            rw [hpairs]
            simpa [List.reverse_cons, List.append_assoc] using hacc


  let searchPrefixes (bound left last : Nat) (subs : List (Nat × Nat)) (seen : Nat) : Bool :=
    (Nat.rec (motive := fun _ => Nat → List (Nat × Nat) → Nat → Bool)
      (fun _ _ _ => true)
      (fun left ih last subs seen =>
        (List.range (bound - last - left)).any fun j =>
          let x := last + 1 + j
          match addNew x subs seen [] with
          | none => false
          | some (next, fresh) => ih x (fresh ++ subs) next) left) last subs seen
  have search_step (bound left last x seen next : ℕ) (subs fresh : List (ℕ × ℕ))
      (hlo : last < x) (hhi : x + left ≤ bound)
      (hnew : addNew x subs seen [] = some (next, fresh))
      (hrest : searchPrefixes bound left x (fresh ++ subs) next = true) :
      searchPrefixes bound (left + 1) last subs seen = true := by
    simp only [searchPrefixes, List.any_eq_true]
    refine ⟨x - last - 1, ?_, ?_⟩
    · simp only [List.mem_range]
      omega
    · have hx : last + 1 + (x - last - 1) = x := by omega
      simp only [hx, hnew]
      exact hrest


  let follows (bound last : ℕ) (subs : List (ℕ × ℕ)) (seen : ℕ) (xs : List ℕ) : Prop :=
    (List.rec (motive := fun _ => ℕ → List (ℕ × ℕ) → ℕ → Prop)
      (fun _ _ _ => True)
      (fun x xs ih last subs seen =>
        last < x ∧ x + xs.length ≤ bound ∧
        ∃ next fresh, addNew x subs seen [] = some (next, fresh) ∧ ih x (fresh ++ subs) next) xs) last subs seen
  have search_complete (bound : ℕ) (xs : List ℕ) :
      ∀ last subs seen, follows bound last subs seen xs →
        searchPrefixes bound xs.length last subs seen = true := by
    induction xs with
    | nil =>
        intro last subs seen h
        rfl
    | cons x xs ih =>
        intro last subs seen h
        rcases h with ⟨hlo, hhi, next, fresh, hnew, hrest⟩
        simp only [List.length_cons]
        exact search_step bound xs.length last x seen next subs fresh hlo hhi hnew (ih x (fresh ++ subs) next hrest)


  have newKeys_eq_newPairs_map (x : ℕ) (subs : List (ℕ × ℕ)) :
      newKeys x subs = (newPairs x subs).map (fun p => p.1 * (12 / p.2)) := by
    induction subs with
    | nil => rfl
    | cons p ps ih =>
        rcases p with ⟨sum, count⟩
        by_cases hc : count = 4
        · subst count
          simpa [newKeys, newPairs] using ih
        · simp only [newKeys, newPairs, List.filterMap_cons]
          have hcb : (count == 4) = false := by simp [hc]
          simp only [hcb, Bool.false_eq_true, ↓reduceIte, List.map_cons]
          congr 1



  have scaled_mean_key (a b k l : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
      (hl1 : 1 ≤ l) (hl4 : l ≤ 4) :
      a * (12 / k) = b * (12 / l) ↔ a * l = b * k := by
    interval_cases k <;> interval_cases l <;> norm_num <;> omega

  have scaled_subset_mean (u v : Finset ℕ) (hu : u.Nonempty) (hv : v.Nonempty)
      (hu4 : u.card ≤ 4) (hv4 : v.card ≤ 4) :
      (∑ x ∈ u, x) * (12 / u.card) = (∑ x ∈ v, x) * (12 / v.card) ↔
        (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card := by
    apply scaled_mean_key
    · exact Finset.card_pos.mpr hu
    · exact hu4
    · exact Finset.card_pos.mpr hv
    · exact hv4



  let representsSubsets (S : Finset ℕ) (subs : List (ℕ × ℕ)) : Prop :=
    ∀ u : Finset ℕ, u ⊆ S → u.card ≤ 4 → ((∑ y ∈ u, y), u.card) ∈ subs

  have newPairs_contains (x sum count : ℕ) (subs : List (ℕ × ℕ))
      (hmem : (sum, count) ∈ subs) (hc : count ≠ 4) :
      (sum + x, count + 1) ∈ newPairs x subs := by
    apply List.mem_filterMap.mpr
    refine ⟨(sum, count), hmem, ?_⟩
    simp [hc]

  have represents_after_extension (S : Finset ℕ) (x seen next : ℕ)
      (subs fresh : List (ℕ × ℕ)) (hrep : representsSubsets S subs)
      (hnew : addNew x subs seen [] = some (next, fresh)) :
      representsSubsets (insert x S) (fresh ++ subs) := by
    have hfresh : fresh = (newPairs x subs).reverse := by
      simpa using addNew_acc x subs seen [] next fresh hnew
    intro u hu huc
    by_cases hx : x ∈ u
    · have hsub : u.erase x ⊆ S := Finset.subset_insert_iff.mp hu
      have herase : (u.erase x).card < 4 := by
        have hc := Finset.card_erase_of_mem hx
        have hp : 1 ≤ u.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      have hp := hrep (u.erase x) hsub (by omega)
      have hn := newPairs_contains x (∑ y ∈ u.erase x, y) (u.erase x).card subs hp (by omega)
      have hsum : (∑ y ∈ u.erase x, y) + x = ∑ y ∈ u, y :=
        Finset.sum_erase_add u (fun y => y) hx
      have hcard : (u.erase x).card + 1 = u.card := by
        have hc := Finset.card_erase_of_mem hx
        have hp : 1 ≤ u.card := Finset.card_pos.mpr ⟨x, hx⟩
        omega
      apply List.mem_append.mpr
      left
      rw [hfresh, List.mem_reverse]
      simpa only [hsum, hcard] using hn
    · have hsub : u ⊆ S := by
        intro y hy
        rcases Finset.mem_insert.mp (hu hy) with hyx | hyS
        · subst y
          exact (hx hy).elim
        · exact hyS
      exact List.mem_append.mpr (Or.inr (hrep u hsub huc))


  let onlyRealSubsets (S : Finset ℕ) (subs : List (ℕ × ℕ)) : Prop :=
    ∀ p ∈ subs, ∃ u : Finset ℕ, u ⊆ S ∧ u.card ≤ 4 ∧ p = ((∑ y ∈ u, y), u.card)

  have onlyReal_after_extension (S : Finset ℕ) (x seen next : ℕ)
      (subs fresh : List (ℕ × ℕ)) (hx : x ∉ S) (hreal : onlyRealSubsets S subs)
      (hnew : addNew x subs seen [] = some (next, fresh)) :
      onlyRealSubsets (insert x S) (fresh ++ subs) := by
    have hfresh : fresh = (newPairs x subs).reverse := by
      simpa using addNew_acc x subs seen [] next fresh hnew
    intro p hp
    rcases List.mem_append.mp hp with hnewpair | hold
    · rw [hfresh, List.mem_reverse] at hnewpair
      simp only [newPairs, List.mem_filterMap] at hnewpair
      obtain ⟨⟨sum, count⟩, hpair, hsome⟩ := hnewpair
      by_cases hc : count = 4
      · simp [hc] at hsome
      · simp [hc] at hsome
        subst p
        obtain ⟨u, hu, huc, hp⟩ := hreal (sum, count) hpair
        have hs : sum = ∑ y ∈ u, y := congrArg Prod.fst hp
        have hcard : count = u.card := congrArg Prod.snd hp
        have hnot : x ∉ u := fun hxu => hx (hu hxu)
        have hcu : u.card < 4 := by omega
        refine ⟨insert x u, ?_, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyu
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hu hyu)
        · rw [Finset.card_insert_of_notMem hnot]
          omega
        · simp only [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot, Prod.mk.injEq]
          constructor
          · omega
          · omega
    · obtain ⟨u, hu, huc, hpair⟩ := hreal p hold
      refine ⟨u, ?_, huc, hpair⟩
      exact hu.trans (Finset.subset_insert x S)


  let smallDistinct (S : Finset ℕ) : Prop :=
    ∀ u v : Finset ℕ, u ⊆ S → v ⊆ S → u.Nonempty → v.Nonempty →
      u.card ≤ 4 → v.card ≤ 4 →
      (∑ y ∈ u, y) * v.card = (∑ y ∈ v, y) * u.card → u = v

  have insert_key_injective (S : Finset ℕ) (x : ℕ) (hx : x ∉ S)
      (hg : smallDistinct (insert x S)) (u v : Finset ℕ) (hu : u ⊆ S) (hv : v ⊆ S)
      (huc : u.card < 4) (hvc : v.card < 4)
      (heq : ((∑ y ∈ u, y) + x) * (12 / (u.card + 1)) =
        ((∑ y ∈ v, y) + x) * (12 / (v.card + 1))) : u = v := by
    have hux : x ∉ u := fun h => hx (hu h)
    have hvx : x ∉ v := fun h => hx (hv h)
    have hu' : insert x u ⊆ insert x S := Finset.insert_subset_insert x hu
    have hv' : insert x v ⊆ insert x S := Finset.insert_subset_insert x hv
    have hu4 : (insert x u).card ≤ 4 := by rw [Finset.card_insert_of_notMem hux]; omega
    have hv4 : (insert x v).card ≤ 4 := by rw [Finset.card_insert_of_notMem hvx]; omega
    have hkey : (∑ y ∈ insert x u, y) * (12 / (insert x u).card) =
        (∑ y ∈ insert x v, y) * (12 / (insert x v).card) := by
      simpa [Finset.sum_insert hux, Finset.sum_insert hvx,
        Finset.card_insert_of_notMem hux, Finset.card_insert_of_notMem hvx, Nat.add_comm] using heq
    have hmean := (scaled_subset_mean (insert x u) (insert x v)
      (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) hu4 hv4).mp hkey
    have hi := hg (insert x u) (insert x v) hu' hv'
      (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) hu4 hv4 hmean
    have herase := congrArg (fun w : Finset ℕ => w.erase x) hi
    simpa [Finset.erase_insert hux, Finset.erase_insert hvx] using herase


  have newPairs_nodup (x : ℕ) (subs : List (ℕ × ℕ)) (hnd : subs.Nodup) :
      (newPairs x subs).Nodup := by
    unfold newPairs
    apply List.Nodup.filterMap ?_ hnd
    intro a b z ha hb
    rcases a with ⟨sa, ca⟩
    rcases b with ⟨sb, cb⟩
    simp only [Option.mem_def] at ha hb
    by_cases hca : ca = 4
    · simp [hca] at ha
    by_cases hcb : cb = 4
    · simp [hcb] at hb
    simp [hca] at ha
    simp [hcb] at hb
    have heq : (sa + x, ca + 1) = (sb + x, cb + 1) := ha.trans hb.symm
    have hs := congrArg Prod.fst heq
    have hc := congrArg Prod.snd heq
    apply Prod.ext <;> simp only <;> omega


  have newKeys_nodup_of_small (S : Finset ℕ) (x : ℕ) (hx : x ∉ S)
      (hg : smallDistinct (insert x S)) (subs : List (ℕ × ℕ))
      (hnd : subs.Nodup) (hreal : onlyRealSubsets S subs) :
      (newKeys x subs).Nodup := by
    rw [newKeys_eq_newPairs_map]
    apply List.Nodup.map_on ?_ (newPairs_nodup x subs hnd)
    intro a ha b hb heq
    simp only [newPairs, List.mem_filterMap] at ha hb
    obtain ⟨⟨sa, ca⟩, hpa, hfa⟩ := ha
    obtain ⟨⟨sb, cb⟩, hpb, hfb⟩ := hb
    have hca : ca ≠ 4 := by intro h; simp [h] at hfa
    have hcb : cb ≠ 4 := by intro h; simp [h] at hfb
    simp [hca] at hfa
    simp [hcb] at hfb
    subst a
    subst b
    obtain ⟨u, hu, huc, hpu⟩ := hreal (sa, ca) hpa
    obtain ⟨v, hv, hvc, hpv⟩ := hreal (sb, cb) hpb
    have hsa : sa = ∑ y ∈ u, y := congrArg Prod.fst hpu
    have hca' : ca = u.card := congrArg Prod.snd hpu
    have hsb : sb = ∑ y ∈ v, y := congrArg Prod.fst hpv
    have hcb' : cb = v.card := congrArg Prod.snd hpv
    have huc' : u.card < 4 := by omega
    have hvc' : v.card < 4 := by omega
    have hkey : ((∑ y ∈ u, y) + x) * (12 / (u.card + 1)) =
        ((∑ y ∈ v, y) + x) * (12 / (v.card + 1)) := by
      simpa [hsa, hca', hsb, hcb'] using heq
    have huv := insert_key_injective S x hx hg u v hu hv huc' hvc' hkey
    subst v
    apply Prod.ext <;> simp only <;> omega


  have old_insert_key_ne (S : Finset ℕ) (x : ℕ) (hx : x ∉ S)
      (hg : smallDistinct (insert x S)) (u v : Finset ℕ) (hu : u ⊆ S) (hv : v ⊆ S)
      (hu0 : u.Nonempty) (huc : u.card ≤ 4) (hvc : v.card < 4) :
      (∑ y ∈ u, y) * (12 / u.card) ≠
        ((∑ y ∈ v, y) + x) * (12 / (v.card + 1)) := by
    intro heq
    have hvx : x ∉ v := fun h => hx (hv h)
    have hu' : u ⊆ insert x S := hu.trans (Finset.subset_insert x S)
    have hv' : insert x v ⊆ insert x S := Finset.insert_subset_insert x hv
    have hv4 : (insert x v).card ≤ 4 := by rw [Finset.card_insert_of_notMem hvx]; omega
    have hkey : (∑ y ∈ u, y) * (12 / u.card) =
        (∑ y ∈ insert x v, y) * (12 / (insert x v).card) := by
      simpa [Finset.sum_insert hvx, Finset.card_insert_of_notMem hvx, Nat.add_comm] using heq
    have hmean := (scaled_subset_mean u (insert x v) hu0 (Finset.insert_nonempty _ _) huc hv4).mp hkey
    have he := hg u (insert x v) hu' hv' hu0 (Finset.insert_nonempty _ _) huc hv4 hmean
    have hxu : x ∈ u := he ▸ Finset.mem_insert_self x v
    exact hx (hu hxu)


  let tracksKeys (subs : List (ℕ × ℕ)) (seen : ℕ) : Prop :=
    ∀ k, seen.testBit k = true ↔ ∃ p ∈ subs, p.2 ≠ 0 ∧ p.1 * (12 / p.2) = k

  have newKeys_fresh_of_small (S : Finset ℕ) (x : ℕ) (hx : x ∉ S)
      (hg : smallDistinct (insert x S)) (subs : List (ℕ × ℕ)) (seen : ℕ)
      (hreal : onlyRealSubsets S subs) (htracks : tracksKeys subs seen) :
      ∀ k ∈ newKeys x subs, seen.testBit k = false := by
    intro k hk
    by_cases hbit : seen.testBit k = true
    · obtain ⟨⟨oldsum, oldcount⟩, hold, holdpos, holdkey⟩ := (htracks k).mp hbit
      rw [newKeys_eq_newPairs_map] at hk
      obtain ⟨⟨newsum, newcount⟩, hnewpair, hkey⟩ := List.mem_map.mp hk
      simp only [newPairs, List.mem_filterMap] at hnewpair
      obtain ⟨⟨basesum, basecount⟩, hbase, hsome⟩ := hnewpair
      have hbase4 : basecount ≠ 4 := by intro h; simp [h] at hsome
      simp [hbase4] at hsome
      have hs : basesum + x = newsum := hsome.1
      have hc : basecount + 1 = newcount := hsome.2
      obtain ⟨u, hu, huc, hupar⟩ := hreal (oldsum, oldcount) hold
      obtain ⟨v, hv, hvc, hvpar⟩ := hreal (basesum, basecount) hbase
      have hsumu : oldsum = ∑ y ∈ u, y := congrArg Prod.fst hupar
      have hcardu : oldcount = u.card := congrArg Prod.snd hupar
      have hsumv : basesum = ∑ y ∈ v, y := congrArg Prod.fst hvpar
      have hcardv : basecount = v.card := congrArg Prod.snd hvpar
      have hu0 : u.Nonempty := Finset.card_pos.mp (by omega)
      have hv3 : v.card < 4 := by omega
      have heq : (∑ y ∈ u, y) * (12 / u.card) =
          ((∑ y ∈ v, y) + x) * (12 / (v.card + 1)) := by
        simp only at hkey
        rw [← hs, ← hc, hsumv, hcardv] at hkey
        rw [hsumu, hcardu] at holdkey
        exact holdkey.trans hkey.symm
      exact (old_insert_key_ne S x hx hg u v hu hv hu0 huc hv3 heq).elim
    · cases hval : seen.testBit k <;> simp_all


  have valid_candidate_extension (S : Finset ℕ) (x : ℕ) (hx : x ∉ S)
      (hg : smallDistinct (insert x S)) (subs : List (ℕ × ℕ)) (seen : ℕ)
      (hnd : subs.Nodup) (hreal : onlyRealSubsets S subs) (htracks : tracksKeys subs seen) :
      ∃ out, addNew x subs seen [] = some out := by
    apply addNew_complete x subs seen []
    · exact newKeys_nodup_of_small S x hx hg subs hnd hreal
    · exact newKeys_fresh_of_small S x hx hg subs seen hreal htracks

  have newPairs_positive (x : ℕ) (subs : List (ℕ × ℕ)) (p : ℕ × ℕ)
      (hp : p ∈ newPairs x subs) : 0 < p.2 := by
    simp only [newPairs, List.mem_filterMap] at hp
    obtain ⟨⟨sum, count⟩, hmem, hsome⟩ := hp
    by_cases hc : count = 4
    · simp [hc] at hsome
    · simp [hc] at hsome
      have hcount : count + 1 = p.2 := congrArg Prod.snd hsome
      omega

  have fresh_keys (x seen next : ℕ) (subs fresh : List (ℕ × ℕ))
      (hnew : addNew x subs seen [] = some (next, fresh)) (k : ℕ) :
      k ∈ newKeys x subs ↔ ∃ p ∈ fresh, p.2 ≠ 0 ∧ p.1 * (12 / p.2) = k := by
    have hfresh : fresh = (newPairs x subs).reverse := by
      simpa using addNew_acc x subs seen [] next fresh hnew
    rw [newKeys_eq_newPairs_map, List.mem_map]
    constructor
    · rintro ⟨p, hp, hkey⟩
      refine ⟨p, ?_, ?_, hkey⟩
      · rw [hfresh, List.mem_reverse]
        exact hp
      · have := newPairs_positive x subs p hp
        omega
    · rintro ⟨p, hp, hpos, hkey⟩
      refine ⟨p, ?_, hkey⟩
      rw [hfresh, List.mem_reverse] at hp
      exact hp


  have tracks_after_extension (x seen next : ℕ) (subs fresh : List (ℕ × ℕ))
      (htracks : tracksKeys subs seen) (hnew : addNew x subs seen [] = some (next, fresh)) :
      tracksKeys (fresh ++ subs) next := by
    intro k
    rw [addNew_bits x subs seen [] next fresh hnew k]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_append]
    rw [htracks k, fresh_keys x seen next subs fresh hnew k]
    constructor
    · rintro (⟨p, hp, hp0, hpk⟩ | ⟨p, hp, hp0, hpk⟩)
      · exact ⟨p, Or.inr hp, hp0, hpk⟩
      · exact ⟨p, Or.inl hp, hp0, hpk⟩
    · rintro ⟨p, hp | hp, hp0, hpk⟩
      · exact Or.inr ⟨p, hp, hp0, hpk⟩
      · exact Or.inl ⟨p, hp, hp0, hpk⟩


  have nodup_after_valid_extension (S : Finset ℕ) (x seen next : ℕ)
      (subs fresh : List (ℕ × ℕ)) (hx : x ∉ S) (hg : smallDistinct (insert x S))
      (hnd : subs.Nodup) (hreal : onlyRealSubsets S subs) (htracks : tracksKeys subs seen)
      (hnew : addNew x subs seen [] = some (next, fresh)) : (fresh ++ subs).Nodup := by
    have hfresh : fresh = (newPairs x subs).reverse := by
      simpa using addNew_acc x subs seen [] next fresh hnew
    rw [List.nodup_append]
    refine ⟨?_, hnd, ?_⟩
    · rw [hfresh]
      exact List.nodup_reverse.mpr (newPairs_nodup x subs hnd)
    · intro a ha b hb heq
      subst b
      have ha' : a ∈ newPairs x subs := by
        rw [hfresh, List.mem_reverse] at ha
        exact ha
      have ha0 : a.2 ≠ 0 := by have := newPairs_positive x subs a ha'; omega
      let k := a.1 * (12 / a.2)
      have hk : k ∈ newKeys x subs := by
        apply (fresh_keys x seen next subs fresh hnew k).mpr
        exact ⟨a, ha, ha0, rfl⟩
      have ht : seen.testBit k = true := (htracks k).mpr ⟨a, hb, ha0, rfl⟩
      have hf := newKeys_fresh_of_small S x hx hg subs seen hreal htracks k hk
      rw [ht] at hf
      cases hf


  have extend_invariants (S : Finset ℕ) (x seen : ℕ) (subs : List (ℕ × ℕ))
      (hx : x ∉ S) (hg : smallDistinct (insert x S))
      (hrep : representsSubsets S subs) (hreal : onlyRealSubsets S subs)
      (hnd : subs.Nodup) (htracks : tracksKeys subs seen) :
      ∃ next fresh, addNew x subs seen [] = some (next, fresh) ∧
        representsSubsets (insert x S) (fresh ++ subs) ∧
        onlyRealSubsets (insert x S) (fresh ++ subs) ∧
        (fresh ++ subs).Nodup ∧ tracksKeys (fresh ++ subs) next := by
    obtain ⟨⟨next, fresh⟩, hnew⟩ := valid_candidate_extension S x hx hg subs seen hnd hreal htracks
    exact ⟨next, fresh, hnew, represents_after_extension S x seen next subs fresh hrep hnew,
      onlyReal_after_extension S x seen next subs fresh hx hreal hnew,
      nodup_after_valid_extension S x seen next subs fresh hx hg hnd hreal htracks hnew,
      tracks_after_extension x seen next subs fresh htracks hnew⟩


  have smallDistinct_mono {S T : Finset ℕ} (hst : S ⊆ T) (h : smallDistinct T) : smallDistinct S := by
    intro u v hu hv hu0 hv0 huc hvc heq
    exact h u v (hu.trans hst) (hv.trans hst) hu0 hv0 huc hvc heq

  let buildable (bound last : ℕ) (S : Finset ℕ) (xs : List ℕ) : Prop :=
    (List.rec (motive := fun _ => ℕ → Finset ℕ → Prop)
      (fun _ _ => True)
      (fun x xs ih last S => last < x ∧ x + xs.length ≤ bound ∧ x ∉ S ∧ ih x (insert x S)) xs) last S
  have buildable_small_follows (bound : ℕ) (G : Finset ℕ) (xs : List ℕ)
      (hg : smallDistinct G) :
      ∀ last S subs seen, S ⊆ G → (∀ x ∈ xs, x ∈ G) →
        buildable bound last S xs → representsSubsets S subs → onlyRealSubsets S subs →
        subs.Nodup → tracksKeys subs seen → follows bound last subs seen xs := by
    induction xs with
    | nil =>
        intro last S subs seen hS hxs hbuild hrep hreal hnd htracks
        trivial
    | cons x xs ih =>
        intro last S subs seen hS hxs hbuild hrep hreal hnd htracks
        rcases hbuild with ⟨hlo, hhi, hx, htail⟩
        have hxG : x ∈ G := hxs x (by simp)
        have hsub : insert x S ⊆ G := Finset.insert_subset hxG hS
        have hsmall : smallDistinct (insert x S) := smallDistinct_mono hsub hg
        obtain ⟨next, fresh, hnew, hrep', hreal', hnd', htracks'⟩ :=
          extend_invariants S x seen subs hx hsmall hrep hreal hnd htracks
        have hxs' : ∀ y ∈ xs, y ∈ G := by
          intro y hy
          exact hxs y (by simp [hy])
        exact ⟨hlo, hhi, next, fresh, hnew,
          ih x (insert x S) (fresh ++ subs) next hsub hxs' htail hrep' hreal' hnd' htracks'⟩

  have valid_buildable_searches (bound : ℕ) (G : Finset ℕ) (xs : List ℕ)
      (hg : smallDistinct G) (last : ℕ) (S : Finset ℕ) (subs : List (ℕ × ℕ)) (seen : ℕ)
      (hS : S ⊆ G) (hxs : ∀ x ∈ xs, x ∈ G) (hbuild : buildable bound last S xs)
      (hrep : representsSubsets S subs) (hreal : onlyRealSubsets S subs)
      (hnd : subs.Nodup) (htracks : tracksKeys subs seen) :
      searchPrefixes bound xs.length last subs seen = true := by
    apply search_complete bound xs last subs seen
    exact buildable_small_follows bound G xs hg last S subs seen hS hxs hbuild hrep hreal hnd htracks



  let prefixStatePositive (xs : List Nat) (subs : List (Nat × Nat)) (seen : Nat) : Option (List (Nat × Nat) × Nat) :=
    (List.rec (motive := fun _ => List (Nat × Nat) → Nat → Option (List (Nat × Nat) × Nat))
      (fun subs seen => some (subs, seen))
      (fun x _ ih subs seen =>
        match addNew x subs seen [] with
        | none => none
        | some (next, fresh) => ih (fresh ++ subs) next) xs) subs seen
  let positivePrefixSearch : Bool :=
    match prefixStatePositive [3,6] [(0,0),(1,1)] 4096 with
    | none => false
    | some (subs, seen) => searchPrefixes 63 4 6 subs seen

  have positive_prefix_search : positivePrefixSearch = false := by
    set_option maxRecDepth 16384 in
      set_option maxHeartbeats 1000000000 in
        decide +kernel

  have positive_prefix_no_four_step_path (xs : List ℕ) (hlen : xs.length = 4) :
      ¬ follows 63 6 [(7,2),(6,1),(9,2),(10,3),(4,2),(3,1),(0,0),(1,1)] 4722384502834449092608 xs := by
    intro h
    have hy := search_complete 63 xs 6 [(7,2),(6,1),(9,2),(10,3),(4,2),(3,1),(0,0),(1,1)] 4722384502834449092608 h
    rw [hlen] at hy
    have hn := positive_prefix_search
    change searchPrefixes 63 4 6 [(7,2),(6,1),(9,2),(10,3),(4,2),(3,1),(0,0),(1,1)] 4722384502834449092608 = false at hn
    rw [hn] at hy
    cases hy



  have initial_rep_one : representsSubsets ({1} : Finset ℕ) [(0,0),(1,1)] := by
    intro u hu huc
    have hcheck : ∀ u ∈ ({1} : Finset ℕ).powerset,
        ((∑ y ∈ u, y), u.card) ∈ ([(0,0),(1,1)] : List (ℕ × ℕ)) := by decide
    exact hcheck u (Finset.mem_powerset.mpr hu)

  have initial_real_one : onlyRealSubsets ({1} : Finset ℕ) [(0,0),(1,1)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨∅, by simp, by decide, by decide⟩
    · exact ⟨{1}, by simp, by decide, by decide⟩

  have initial_tracks_one : tracksKeys [(0,0),(1,1)] 4096 := by
    intro k
    change (2^12 : ℕ).testBit k = true ↔ _
    rw [Nat.testBit_two_pow]
    simp

  have prefix_136_exclusion_internal (r s t w : ℕ)
      (hr : 6 < r) (hrs : r < s) (hst : s < t) (htw : t < w) (hw : w ≤ 63) :
      ¬ smallDistinct ({1, 3, 6, r, s, t, w} : Finset ℕ) := by
    intro hg
    let G : Finset ℕ := {1, 3, 6, r, s, t, w}
    have hG : smallDistinct G := hg
    have hsmall3 : smallDistinct (insert 3 ({1} : Finset ℕ)) := by
      apply smallDistinct_mono ?_ hG
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [G]
    have hnew3 : addNew 3 [(0,0),(1,1)] 4096 [] = some (68736258048, [(4,2),(3,1)]) := by decide
    have hrep3 := represents_after_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] initial_rep_one hnew3
    have hreal3 := onlyReal_after_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] (by decide) initial_real_one hnew3
    have hnd3 := nodup_after_valid_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] (by decide) hsmall3 (by decide) initial_real_one initial_tracks_one hnew3
    have htracks3 := tracks_after_extension 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] initial_tracks_one hnew3
    have hsmall6 : smallDistinct (insert 6 (insert 3 ({1} : Finset ℕ))) := by
      apply smallDistinct_mono ?_ hG
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [G]
    have hnew6 : addNew 6 [(4,2),(3,1),(0,0),(1,1)] 68736258048 [] =
        some (4722384502834449092608, [(7,2),(6,1),(9,2),(10,3)]) := by decide
    have hrep6 := represents_after_extension (insert 3 ({1} : Finset ℕ)) 6 68736258048 4722384502834449092608
      [(4,2),(3,1),(0,0),(1,1)] [(7,2),(6,1),(9,2),(10,3)] hrep3 hnew6
    have hreal6 := onlyReal_after_extension (insert 3 ({1} : Finset ℕ)) 6 68736258048 4722384502834449092608
      [(4,2),(3,1),(0,0),(1,1)] [(7,2),(6,1),(9,2),(10,3)] (by decide) hreal3 hnew6
    have hnd6 := nodup_after_valid_extension (insert 3 ({1} : Finset ℕ)) 6 68736258048 4722384502834449092608
      [(4,2),(3,1),(0,0),(1,1)] [(7,2),(6,1),(9,2),(10,3)] (by decide) hsmall6 hnd3 hreal3 htracks3 hnew6
    have htracks6 := tracks_after_extension 6 68736258048 4722384502834449092608
      [(4,2),(3,1),(0,0),(1,1)] [(7,2),(6,1),(9,2),(10,3)] htracks3 hnew6
    have hsub : insert 6 (insert 3 ({1} : Finset ℕ)) ⊆ G := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [G]
    have hxs : ∀ x ∈ [r,s,t,w], x ∈ G := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [G]
    have hbuild : buildable 63 6 (insert 6 (insert 3 ({1} : Finset ℕ))) [r,s,t,w] := by
      simp only [buildable, List.length_cons, List.length_nil, Finset.mem_insert, Finset.mem_singleton, not_or, and_true, zero_add]
      repeat' apply And.intro <;> omega
    have hpath := buildable_small_follows 63 G [r,s,t,w] hG 6 (insert 6 (insert 3 ({1} : Finset ℕ)))
      [(7,2),(6,1),(9,2),(10,3),(4,2),(3,1),(0,0),(1,1)] 4722384502834449092608
      hsub hxs hbuild hrep6 hreal6 hnd6 htracks6
    exact positive_prefix_no_four_step_path [r,s,t,w] (by rfl) hpath


  let positivePrefixSearch7 : Bool :=
    match prefixStatePositive [3,7] [(0,0),(1,1)] 4096 with
    | none => false
    | some (subs, seen) => searchPrefixes 63 4 7 subs seen

  have prefix_137_search : positivePrefixSearch7 = false := by
    set_option maxRecDepth 16384 in
      set_option maxHeartbeats 1000000000 in
        decide +kernel

  have prefix_137_no_path (xs : List ℕ) (hlen : xs.length = 4) :
      ¬ follows 63 7 [(8,2),(7,1),(10,2),(11,3),(4,2),(3,1),(0,0),(1,1)] 19342814267054707301158912 xs := by
    intro h
    have hy := search_complete 63 xs 7 [(8,2),(7,1),(10,2),(11,3),(4,2),(3,1),(0,0),(1,1)] 19342814267054707301158912 h
    rw [hlen] at hy
    have hn := prefix_137_search
    change searchPrefixes 63 4 7 [(8,2),(7,1),(10,2),(11,3),(4,2),(3,1),(0,0),(1,1)] 19342814267054707301158912 = false at hn
    rw [hn] at hy
    cases hy

  have prefix_137_exclusion_internal (r s t w : ℕ)
      (hr : 7 < r) (hrs : r < s) (hst : s < t) (htw : t < w) (hw : w ≤ 63) :
      ¬ smallDistinct ({1, 3, 7, r, s, t, w} : Finset ℕ) := by
    intro hg
    let G : Finset ℕ := {1, 3, 7, r, s, t, w}
    have hG : smallDistinct G := hg
    have hsmall3 : smallDistinct (insert 3 ({1} : Finset ℕ)) := by
      apply smallDistinct_mono ?_ hG
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [G]
    have hnew3 : addNew 3 [(0,0),(1,1)] 4096 [] = some (68736258048, [(4,2),(3,1)]) := by decide
    have hrep3 := represents_after_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] initial_rep_one hnew3
    have hreal3 := onlyReal_after_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] (by decide) initial_real_one hnew3
    have hnd3 := nodup_after_valid_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] (by decide) hsmall3 (by decide) initial_real_one initial_tracks_one hnew3
    have htracks3 := tracks_after_extension 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] initial_tracks_one hnew3
    have hsmall7 : smallDistinct (insert 7 (insert 3 ({1} : Finset ℕ))) := by
      apply smallDistinct_mono ?_ hG
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [G]
    have hnew7 : addNew 7 [(4,2),(3,1),(0,0),(1,1)] 68736258048 [] =
        some (19342814267054707301158912, [(8,2),(7,1),(10,2),(11,3)]) := by decide
    have hrep7 := represents_after_extension (insert 3 ({1} : Finset ℕ)) 7 68736258048 19342814267054707301158912
      [(4,2),(3,1),(0,0),(1,1)] [(8,2),(7,1),(10,2),(11,3)] hrep3 hnew7
    have hreal7 := onlyReal_after_extension (insert 3 ({1} : Finset ℕ)) 7 68736258048 19342814267054707301158912
      [(4,2),(3,1),(0,0),(1,1)] [(8,2),(7,1),(10,2),(11,3)] (by decide) hreal3 hnew7
    have hnd7 := nodup_after_valid_extension (insert 3 ({1} : Finset ℕ)) 7 68736258048 19342814267054707301158912
      [(4,2),(3,1),(0,0),(1,1)] [(8,2),(7,1),(10,2),(11,3)] (by decide) hsmall7 hnd3 hreal3 htracks3 hnew7
    have htracks7 := tracks_after_extension 7 68736258048 19342814267054707301158912
      [(4,2),(3,1),(0,0),(1,1)] [(8,2),(7,1),(10,2),(11,3)] htracks3 hnew7
    have hsub : insert 7 (insert 3 ({1} : Finset ℕ)) ⊆ G := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [G]
    have hxs : ∀ x ∈ [r,s,t,w], x ∈ G := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [G]
    have hbuild : buildable 63 7 (insert 7 (insert 3 ({1} : Finset ℕ))) [r,s,t,w] := by
      simp only [buildable, List.length_cons, List.length_nil, Finset.mem_insert, Finset.mem_singleton, not_or, and_true, zero_add]
      repeat' apply And.intro <;> omega
    have hpath := buildable_small_follows 63 G [r,s,t,w] hG 7 (insert 7 (insert 3 ({1} : Finset ℕ)))
      [(8,2),(7,1),(10,2),(11,3),(4,2),(3,1),(0,0),(1,1)] 19342814267054707301158912
      hsub hxs hbuild hrep7 hreal7 hnd7 htracks7
    exact prefix_137_no_path [r,s,t,w] (by rfl) hpath


  let positivePrefixSearch8 : Bool :=
    match prefixStatePositive [3,8] [(0,0),(1,1)] 4096 with
    | none => false
    | some (subs, seen) => searchPrefixes 63 4 8 subs seen

  have prefix_138_search : positivePrefixSearch8 = false := by
    set_option maxRecDepth 16384 in
      set_option maxHeartbeats 1000000000 in
        decide +kernel

  have prefix_138_no_path (xs : List ℕ) (hlen : xs.length = 4) :
      ¬ follows 63 8 [(9,2),(8,1),(11,2),(12,3),(4,2),(3,1),(0,0),(1,1)] 79228162588069609830604607488 xs := by
    intro h
    have hy := search_complete 63 xs 8 [(9,2),(8,1),(11,2),(12,3),(4,2),(3,1),(0,0),(1,1)] 79228162588069609830604607488 h
    rw [hlen] at hy
    have hn := prefix_138_search
    change searchPrefixes 63 4 8 [(9,2),(8,1),(11,2),(12,3),(4,2),(3,1),(0,0),(1,1)] 79228162588069609830604607488 = false at hn
    rw [hn] at hy
    cases hy

  have prefix_138_exclusion_internal (r s t w : ℕ)
      (hr : 8 < r) (hrs : r < s) (hst : s < t) (htw : t < w) (hw : w ≤ 63) :
      ¬ smallDistinct ({1, 3, 8, r, s, t, w} : Finset ℕ) := by
    intro hg
    let G : Finset ℕ := {1, 3, 8, r, s, t, w}
    have hG : smallDistinct G := hg
    have hsmall3 : smallDistinct (insert 3 ({1} : Finset ℕ)) := by
      apply smallDistinct_mono ?_ hG
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [G]
    have hnew3 : addNew 3 [(0,0),(1,1)] 4096 [] = some (68736258048, [(4,2),(3,1)]) := by decide
    have hrep3 := represents_after_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] initial_rep_one hnew3
    have hreal3 := onlyReal_after_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] (by decide) initial_real_one hnew3
    have hnd3 := nodup_after_valid_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] (by decide) hsmall3 (by decide) initial_real_one initial_tracks_one hnew3
    have htracks3 := tracks_after_extension 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] initial_tracks_one hnew3
    have hsmall8 : smallDistinct (insert 8 (insert 3 ({1} : Finset ℕ))) := by
      apply smallDistinct_mono ?_ hG
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [G]
    have hnew8 : addNew 8 [(4,2),(3,1),(0,0),(1,1)] 68736258048 [] =
        some (79228162588069609830604607488, [(9,2),(8,1),(11,2),(12,3)]) := by decide
    have hrep8 := represents_after_extension (insert 3 ({1} : Finset ℕ)) 8 68736258048 79228162588069609830604607488
      [(4,2),(3,1),(0,0),(1,1)] [(9,2),(8,1),(11,2),(12,3)] hrep3 hnew8
    have hreal8 := onlyReal_after_extension (insert 3 ({1} : Finset ℕ)) 8 68736258048 79228162588069609830604607488
      [(4,2),(3,1),(0,0),(1,1)] [(9,2),(8,1),(11,2),(12,3)] (by decide) hreal3 hnew8
    have hnd8 := nodup_after_valid_extension (insert 3 ({1} : Finset ℕ)) 8 68736258048 79228162588069609830604607488
      [(4,2),(3,1),(0,0),(1,1)] [(9,2),(8,1),(11,2),(12,3)] (by decide) hsmall8 hnd3 hreal3 htracks3 hnew8
    have htracks8 := tracks_after_extension 8 68736258048 79228162588069609830604607488
      [(4,2),(3,1),(0,0),(1,1)] [(9,2),(8,1),(11,2),(12,3)] htracks3 hnew8
    have hsub : insert 8 (insert 3 ({1} : Finset ℕ)) ⊆ G := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [G]
    have hxs : ∀ x ∈ [r,s,t,w], x ∈ G := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [G]
    have hbuild : buildable 63 8 (insert 8 (insert 3 ({1} : Finset ℕ))) [r,s,t,w] := by
      simp only [buildable, List.length_cons, List.length_nil, Finset.mem_insert, Finset.mem_singleton, not_or, and_true, zero_add]
      repeat' apply And.intro <;> omega
    have hpath := buildable_small_follows 63 G [r,s,t,w] hG 8 (insert 8 (insert 3 ({1} : Finset ℕ)))
      [(9,2),(8,1),(11,2),(12,3),(4,2),(3,1),(0,0),(1,1)] 79228162588069609830604607488
      hsub hxs hbuild hrep8 hreal8 hnd8 htracks8
    exact prefix_138_no_path [r,s,t,w] (by rfl) hpath


  let positivePrefixSearchQ (q : Nat) : Bool :=
    match prefixStatePositive [3,q] [(0,0),(1,1)] 4096 with
    | none => false
    | some (subs, seen) => searchPrefixes 63 4 q subs seen

  have generic_positive_search (q r s t w : ℕ)
      (hq : 3 < q) (hr : q < r) (hrs : r < s) (hst : s < t) (htw : t < w) (hw : w ≤ 63)
      (hg : smallDistinct ({1,3,q,r,s,t,w} : Finset ℕ)) : positivePrefixSearchQ q = true := by
    let G : Finset ℕ := {1,3,q,r,s,t,w}
    have hsmall3 : smallDistinct (insert 3 ({1} : Finset ℕ)) := by
      apply smallDistinct_mono ?_ hg
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [G]
    have hnew3 : addNew 3 [(0,0),(1,1)] 4096 [] = some (68736258048, [(4,2),(3,1)]) := by decide
    have hrep3 := represents_after_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] initial_rep_one hnew3
    have hreal3 := onlyReal_after_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] (by decide) initial_real_one hnew3
    have hnd3 := nodup_after_valid_extension ({1} : Finset ℕ) 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] (by decide) hsmall3 (by decide) initial_real_one initial_tracks_one hnew3
    have htracks3 := tracks_after_extension 3 4096 68736258048 [(0,0),(1,1)] [(4,2),(3,1)] initial_tracks_one hnew3
    have hsmallq : smallDistinct (insert q (insert 3 ({1} : Finset ℕ))) := by
      apply smallDistinct_mono ?_ hg
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [G]
    have hqnew : q ∉ insert 3 ({1} : Finset ℕ) := by simp; omega
    obtain ⟨next, fresh, hnewq, hrepq, hrealq, hndq, htracksq⟩ :=
      extend_invariants (insert 3 ({1} : Finset ℕ)) q 68736258048 [(4,2),(3,1),(0,0),(1,1)] hqnew hsmallq hrep3 hreal3 hnd3 htracks3
    have hsub : insert q (insert 3 ({1} : Finset ℕ)) ⊆ G := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [G]
    have hxs : ∀ x ∈ [r,s,t,w], x ∈ G := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [G]
    have hbuild : buildable 63 q (insert q (insert 3 ({1} : Finset ℕ))) [r,s,t,w] := by
      simp only [buildable, List.length_cons, List.length_nil, Finset.mem_insert, Finset.mem_singleton, not_or, and_true, zero_add]
      repeat' apply And.intro <;> omega
    have hsearch := valid_buildable_searches 63 G [r,s,t,w] hg q (insert q (insert 3 ({1} : Finset ℕ)))
      (fresh ++ [(4,2),(3,1),(0,0),(1,1)]) next hsub hxs hbuild hrepq hrealq hndq htracksq
    simp only [List.length_cons, List.length_nil] at hsearch
    simp [positivePrefixSearchQ, prefixStatePositive, hnew3, hnewq, hsearch]

  have high_search_certificate : (List.range 30).all (fun i => !positivePrefixSearchQ (30+i)) = true := by
    set_option maxRecDepth 16384 in
      set_option maxHeartbeats 1000000000 in
        decide +kernel
  have mid_search_certificate : (List.range 10).all (fun i => !positivePrefixSearchQ (20+i)) = true := by
    set_option maxRecDepth 16384 in
      set_option maxHeartbeats 1000000000 in
        decide +kernel

  have high_search_false (q : ℕ) (hlo : 20 ≤ q) (hhi : q ≤ 59) : positivePrefixSearchQ q = false := by
    by_cases h30 : 30 ≤ q
    · have hi : q - 30 ∈ List.range 30 := by simp; omega
      have hf := (List.all_eq_true.mp high_search_certificate) (q-30) hi
      have hqeq : 30 + (q - 30) = q := by omega
      simpa [hqeq] using hf
    · have hi : q - 20 ∈ List.range 10 := by simp; omega
      have hf := (List.all_eq_true.mp mid_search_certificate) (q-20) hi
      have hqeq : 20 + (q - 20) = q := by omega
      simpa [hqeq] using hf

  have high_prefix_exclusion (q r s t w : ℕ) (hlo : 20 ≤ q) (hr : q < r)
      (hrs : r < s) (hst : s < t) (htw : t < w) (hw : w ≤ 63) :
      ¬ smallDistinct ({1,3,q,r,s,t,w} : Finset ℕ) := by
    intro hg
    have hhi : q ≤ 59 := by omega
    have hf := high_search_false q hlo hhi
    have ht := generic_positive_search q r s t w (by omega) hr hrs hst htw hw hg
    rw [hf] at ht
    cases ht

  rcases hq with rfl | rfl | rfl | hq
  · exact prefix_136_exclusion_internal r s t w hr hrs hst htw hw
  · exact prefix_137_exclusion_internal r s t w hr hrs hst htw hw
  · exact prefix_138_exclusion_internal r s t w hr hrs hst htw hw
  · exact high_prefix_exclusion q r s t w hq hr hrs hst htw hw


theorem prefix_136_sieve (S : Finset ℕ) (hc : S.card = 7) (h1 : 1 ∈ S)
    (hb : ∀ x ∈ S, 0 < x ∧ x ≤ 63)
    (hsmall : ∀ u v : Finset ℕ, u ⊆ S → v ⊆ S → u.Nonempty → v.Nonempty →
      u.card ≤ 4 → v.card ≤ 4 →
      (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v) :
    (S.orderEmbOfFin hc) 1 ≠ 3 ∨ ((S.orderEmbOfFin hc) 2 ≠ 6 ∧ (S.orderEmbOfFin hc) 2 ≠ 7 ∧ (S.orderEmbOfFin hc) 2 ≠ 8 ∧ (S.orderEmbOfFin hc) 2 < 20) := by
  by_contra hn
  push Not at hn
  let e := S.orderEmbOfFin hc
  let v : Fin 7 → ℕ := e
  have hmem (i : Fin 7) : v i ∈ S := S.orderEmbOfFin_mem hc i
  have hlo : 1 ≤ v 0 := (hb (v 0) (hmem 0)).1
  have hmin : v 0 ≤ 1 := by
    have hrange : 1 ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact h1
    obtain ⟨i, hi⟩ := hrange
    have hmono := e.monotone (show (0 : Fin 7) ≤ i by omega)
    change v 0 ≤ v i at hmono
    change v i = 1 at hi
    omega
  have hv0 : v 0 = 1 := by omega
  have hv1 : v 1 = 3 := hn.1
  have hv2 : v 2 = 6 ∨ v 2 = 7 ∨ v 2 = 8 ∨ 20 ≤ v 2 := by
    by_cases h : v 2 = 6
    · exact Or.inl h
    · by_cases h7 : v 2 = 7
      · exact Or.inr (Or.inl h7)
      · by_cases h8 : v 2 = 8
        · exact Or.inr (Or.inr (Or.inl h8))
        · have h20 := hn.2 h h7 h8
          exact Or.inr (Or.inr (Or.inr (by omega)))
  have hr : v 2 < v 3 := e.strictMono (by decide)
  have hrs : v 3 < v 4 := e.strictMono (by decide)
  have hst : v 4 < v 5 := e.strictMono (by decide)
  have htw : v 5 < v 6 := e.strictMono (by decide)
  have hw : v 6 ≤ 63 := (hb (v 6) (hmem 6)).2
  have hsub : ({1, 3, v 2, v 3, v 4, v 5, v 6} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv0 ▸ hmem 0
    · exact hv1 ▸ hmem 1
    · exact hmem 2
    · exact hmem 3
    · exact hmem 4
    · exact hmem 5
    · exact hmem 6
  apply prefix_136_138_full (v 2) (v 3) (v 4) (v 5) (v 6) hv2 hr hrs hst htw hw
  intro u v hu hv hu0 hv0 huc hvc heq
  exact hsmall u v (hu.trans hsub) (hv.trans hsub) hu0 hv0 huc hvc heq


theorem discharge_prefix136
    (h : ∀ m : ℕ, 36 ≤ m → m ≤ 63 → ∀ (S : Finset ℕ) (hc : S.card = 7),
      1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) →
      2 * (∑ x ∈ S, x) ≤ S.card * (m + 1) →
      (∀ u v : Finset ℕ, u ⊆ S → v ⊆ S → u.Nonempty → v.Nonempty →
        u.card ≤ 4 → v.card ≤ 4 →
        (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v) →
      ((S.orderEmbOfFin hc) 1 ≠ 3 ∨ ((S.orderEmbOfFin hc) 2 ≠ 6 ∧ (S.orderEmbOfFin hc) 2 ≠ 7 ∧ (S.orderEmbOfFin hc) 2 ≠ 8 ∧ (S.orderEmbOfFin hc) 2 < 20)) →
      S = {1, 2, 5, 13, 26, 55, 61}) :
    ∀ m : ℕ, 36 ≤ m → m ≤ 63 → ∀ S : Finset ℕ,
      S.card = 7 → 1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) →
      2 * (∑ x ∈ S, x) ≤ S.card * (m + 1) →
      (∀ u v : Finset ℕ, u ⊆ S → v ⊆ S → u.Nonempty → v.Nonempty →
        u.card ≤ 4 → v.card ≤ 4 →
        (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v) →
      S = {1, 2, 5, 13, 26, 55, 61} := by
  intro m hlo hhi S hc h1 hm hb hs hsmall
  apply h m hlo hhi S hc h1 hm hb hs hsmall
  apply prefix_136_sieve S hc h1 ?_ hsmall
  intro x hx
  have ht := hb x hx
  omega


end SevenBoundaryCertificate

namespace OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a259544 SevenBoundaryCertificate
open scoped BigOperators

def H1 : Prop := ∀ m : ℕ, 36 ≤ m → m ≤ 63 → ∀ (S : Finset ℕ) (hc : S.card = 7),
  1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) →
  2 * (∑ x ∈ S, x) ≤ S.card * (m + 1) →
  (∀ u v : Finset ℕ, u ⊆ S → v ⊆ S → u.Nonempty → v.Nonempty →
    u.card ≤ 4 → v.card ≤ 4 →
    (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v) →
  ((S.orderEmbOfFin hc) 1 ≠ 3 ∨ ((S.orderEmbOfFin hc) 2 ≠ 6 ∧ (S.orderEmbOfFin hc) 2 ≠ 7 ∧ (S.orderEmbOfFin hc) 2 ≠ 8 ∧ (S.orderEmbOfFin hc) 2 < 20)) →
  S = {1, 2, 5, 13, 26, 55, 61}

def H2 : Prop := ∀ m : ℕ, 65 ≤ m → m ≤ 127 → ∀ S : Finset ℕ,
  S.card = 8 → 1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) →
  2 * (∑ x ∈ S, x) ≤ S.card * (m + 1) →
  (∀ u v : Finset ℕ, u ⊆ S → v ⊆ S → u.Nonempty → v.Nonempty →
    u.card ≤ 4 → v.card ≤ 4 →
    (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v) →
  ¬ hasDistinctMeans S

theorem main : H1 → H2 → OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hn hn8
  have hx1 := discharge_prefix136 h1
  have hu1 := discharge_seven_unique hx1
  have hp1 := discharge_small_subsets 7 36 63 hu1
  have hs1 := discharge_reflection 7 36 63 hp1
  have h1' := discharge_normalized_max 7 36 63 (by omega) seven_lower36 hs1
  have hseven := seven_bound_from_remaining36 h1'
  have h65 := eight_lower65_of_seven hseven
  have hp2 := discharge_small_subsets 8 65 127 h2
  have hs2 := discharge_reflection 8 65 127 hp2
  have h2' := discharge_normalized_max 8 65 127 (by omega) h65 hs2
  have h7 : n = 7 ∨ n = 8 := by omega
  rcases h7 with rfl | rfl
  · simpa using hseven
  · simpa using eight_target_from_seven hseven h2'

end OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R1
