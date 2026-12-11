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


end SevenBoundaryCertificate

namespace OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a259544 SevenBoundaryCertificate
open scoped BigOperators

def H1 : Prop := ∀ m : ℕ, 36 ≤ m → m ≤ 63 → ∀ S : Finset ℕ,
  S.card = 7 → 1 ∈ S → m ∈ S → (∀ x ∈ S, 0 < x ∧ x ≤ m) →
  2 * (∑ x ∈ S, x) ≤ S.card * (m + 1) →
  (∀ u v : Finset ℕ, u ⊆ S → v ⊆ S → u.Nonempty → v.Nonempty →
    u.card ≤ 4 → v.card ≤ 4 →
    (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v) →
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
  have hu1 := discharge_seven_unique h1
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
