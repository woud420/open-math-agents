import A211384OddTripleAdditive

/-!
# Combining odd quotient inequalities at specific small pairs
-/

namespace A211384OddTriple

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

theorem Row.p3q13 (h : Row 3 13 r) : Loss 3 13 r := by
  apply h.extract (k:=3) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.S 3 5 5 (by decide) (by decide) (by decide)
  have hs1 := h.S 3 7 1 (by decide) (by decide) (by decide)
  have hs2 := h.S 5 13 1 (by decide) (by decide) (by decide)
  have hw7 := h.W 13 15 (by decide) (by decide)
  have hw8 := h.W 21 25 (by decide) (by decide)
  have hw9 := h.W 65 78 (by decide) (by decide)
  have hw10 := h.W 75 78 (by decide) (by decide)
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q31 (h : Row 3 31 r) : Loss 3 31 r := by
  apply h.extract (k:=3) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.S 3 7 1 (by decide) (by decide) (by decide)
  have hs1 := h.S 5 7 5 (by decide) (by decide) (by decide)
  have hs2 := h.S 5 37 1 (by decide) (by decide) (by decide)
  have hw6 := h.W 21 25 (by decide) (by decide)
  have hw7 := h.W 31 35 (by decide) (by decide)
  have hw8 := h.W 31 37 (by decide) (by decide)
  have hw9 := h.W 175 186 (by decide) (by decide)
  have hw10 := h.W 185 186 (by decide) (by decide)
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q97 (h : Row 3 97 r) : Loss 3 97 r := by
  apply h.extract (k:=3) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.S 3 7 1 (by decide) (by decide) (by decide)
  have hs1 := h.S 5 23 5 (by decide) (by decide) (by decide)
  have hs2 := h.S 5 113 1 (by decide) (by decide) (by decide)
  have hw6 := h.W 21 25 (by decide) (by decide)
  have hw7 := h.W 97 113 (by decide) (by decide)
  have hw8 := h.W 97 115 (by decide) (by decide)
  have hw9 := h.W 565 582 (by decide) (by decide)
  have hw10 := h.W 575 582 (by decide) (by decide)
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p5q23 (h : Row 5 23 r) : Loss 5 23 r := by
  apply h.extract (k:=5) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.S 3 7 9 (by decide) (by decide) (by decide)
  have hs1 := h.S 3 23 1 (by decide) (by decide) (by decide)
  have hs2 := h.S 3 23 3 (by decide) (by decide) (by decide)
  have hs3 := h.S 5 11 1 (by decide) (by decide) (by decide)
  have hw8 := h.W 23 27 (by decide) (by decide)
  have hw9 := h.W 55 63 (by decide) (by decide)
  have hw11 := h.W 189 230 (by decide) (by decide)
  have hw12 := h.W 207 230 (by decide) (by decide)
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p5q41 (h : Row 5 41 r) : Loss 5 41 r := by
  apply h.extract (k:=5) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.S 3 7 19 (by decide) (by decide) (by decide)
  have hs1 := h.S 3 43 1 (by decide) (by decide) (by decide)
  have hs2 := h.S 5 11 1 (by decide) (by decide) (by decide)
  have hs3 := h.S 7 19 3 (by decide) (by decide) (by decide)
  have hw6 := h.W 19 21 (by decide) (by decide)
  have hw7 := h.W 41 43 (by decide) (by decide)
  have hw8 := h.W 41 57 (by decide) (by decide)
  have hw9 := h.W 55 57 (by decide) (by decide)
  have hw10 := h.W 129 133 (by decide) (by decide)
  have hw11 := h.W 399 410 (by decide) (by decide)
  have hw12 := h.W 399 410 (by decide) (by decide)
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p5q43 (h : Row 5 43 r) : Loss 5 43 r := by
  apply h.extract (k:=5) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.S 3 7 19 (by decide) (by decide) (by decide)
  have hs1 := h.S 3 43 1 (by decide) (by decide) (by decide)
  have hs2 := h.S 5 11 1 (by decide) (by decide) (by decide)
  have hs3 := h.S 7 19 3 (by decide) (by decide) (by decide)
  have hw6 := h.W 19 21 (by decide) (by decide)
  have hw8 := h.W 43 57 (by decide) (by decide)
  have hw9 := h.W 55 57 (by decide) (by decide)
  have hw10 := h.W 129 133 (by decide) (by decide)
  have hw11 := h.W 399 430 (by decide) (by decide)
  have hw12 := h.W 399 430 (by decide) (by decide)
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p7q17 (h : Row 7 17 r) : Loss 7 17 r := by
  apply h.extract (k:=17) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.S 3 5 13 (by decide) (by decide) (by decide)
  have hs1 := h.S 3 7 1 (by decide) (by decide) (by decide)
  have hs2 := h.S 3 7 3 (by decide) (by decide) (by decide)
  have hs3 := h.S 13 17 1 (by decide) (by decide) (by decide)
  have hw4 := h.W 7 9 (by decide) (by decide)
  have hw9 := h.W 35 39 (by decide) (by decide)
  have hw10 := h.W 63 65 (by decide) (by decide)
  have hw11 := h.W 195 238 (by decide) (by decide)
  have hw12 := h.W 221 238 (by decide) (by decide)
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p7q29 (h : Row 7 29 r) : Loss 7 29 r := by
  apply h.extract (k:=7) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.S 3 11 11 (by decide) (by decide) (by decide)
  have hs1 := h.S 7 17 1 (by decide) (by decide) (by decide)
  have hs2 := h.S 13 31 1 (by decide) (by decide) (by decide)
  have hw4 := h.W 11 13 (by decide) (by decide)
  have hw5 := h.W 15 17 (by decide) (by decide)
  have hw6 := h.W 29 31 (by decide) (by decide)
  have hw7 := h.W 29 33 (by decide) (by decide)
  have hw8 := h.W 119 121 (by decide) (by decide)
  have hw9 := h.W 363 406 (by decide) (by decide)
  have hw10 := h.W 403 406 (by decide) (by decide)
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q37 (h : Row 3 37 r) :
    w r 7 ≤ 3*price 3 37 r + w r 3 := by
  have h₀ := h.bound
  have hs0 := h.S 3 5 13 (by decide) (by decide) (by decide)
  have hs1 := h.S 3 7 1 (by decide) (by decide) (by decide)
  have hs2 := h.S 3 23 1 (by decide) (by decide) (by decide)
  have hs3 := h.S 3 73 1 (by decide) (by decide) (by decide)
  have hs4 := h.S 5 13 3 (by decide) (by decide) (by decide)
  have hw8 := h.W 13 15 (by decide) (by decide)
  have hw9 := h.W 21 23 (by decide) (by decide)
  have hw10 := h.W 37 39 (by decide) (by decide)
  have hw11 := h.W 37 39 (by decide) (by decide)
  have hw12 := h.W 37 65 (by decide) (by decide)
  have hw13 := h.W 69 73 (by decide) (by decide)
  have hw14 := h.W 195 222 (by decide) (by decide)
  have hw15 := h.W 195 222 (by decide) (by decide)
  have hw16 := h.W 219 222 (by decide) (by decide)
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at *
  linarith

end A211384OddTriple
#print axioms A211384OddTriple.Row.p3q13
#print axioms A211384OddTriple.Row.p3q31
#print axioms A211384OddTriple.Row.p3q97
#print axioms A211384OddTriple.Row.p5q23
#print axioms A211384OddTriple.Row.p5q41
#print axioms A211384OddTriple.Row.p5q43
#print axioms A211384OddTriple.Row.p7q17
#print axioms A211384OddTriple.Row.p7q29
#print axioms A211384OddTriple.Row.p3q37
