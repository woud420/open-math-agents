import A211384OddTripleLow

/-!
# Accounting for all losses at specific small pairs
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

theorem Row.p3q13 (h : Row 3 13 r B) : Cost 3 13 r B := by
  apply h.collect 3 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=5) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=3) (t:=7) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=5) (t:=13) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw7 := h.W 13 15 (by decide) (by decide)
  have hw8 := h.W 21 25 (by decide) (by decide)
  have hw9 := h.W 65 78 (by decide) (by decide)
  have hw10 := h.W 75 78 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q31 (h : Row 3 31 r B) : Cost 3 31 r B := by
  apply h.collect 3 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=7) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=5) (t:=7) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=5) (t:=37) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw6 := h.W 21 25 (by decide) (by decide)
  have hw7 := h.W 31 35 (by decide) (by decide)
  have hw8 := h.W 31 37 (by decide) (by decide)
  have hw9 := h.W 175 186 (by decide) (by decide)
  have hw10 := h.W 185 186 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q97 (h : Row 3 97 r B) : Cost 3 97 r B := by
  apply h.collect 3 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=7) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=5) (t:=23) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=5) (t:=113) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw6 := h.W 21 25 (by decide) (by decide)
  have hw7 := h.W 97 113 (by decide) (by decide)
  have hw8 := h.W 97 115 (by decide) (by decide)
  have hw9 := h.W 565 582 (by decide) (by decide)
  have hw10 := h.W 575 582 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p5q23 (h : Row 5 23 r B) : Cost 5 23 r B := by
  apply h.collect 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=7) (d:=9) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=3) (t:=23) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=3) (t:=23) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs3 := h.atom (s:=5) (t:=11) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw8 := h.W 23 27 (by decide) (by decide)
  have hw9 := h.W 55 63 (by decide) (by decide)
  have hw11 := h.W 189 230 (by decide) (by decide)
  have hw12 := h.W 207 230 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p5q41 (h : Row 5 41 r B) : Cost 5 41 r B := by
  apply h.collect 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=7) (d:=19) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=3) (t:=43) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=5) (t:=11) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs3 := h.atom (s:=7) (t:=19) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw6 := h.W 19 21 (by decide) (by decide)
  have hw7 := h.W 41 43 (by decide) (by decide)
  have hw8 := h.W 41 57 (by decide) (by decide)
  have hw9 := h.W 55 57 (by decide) (by decide)
  have hw10 := h.W 129 133 (by decide) (by decide)
  have hw11 := h.W 399 410 (by decide) (by decide)
  have hw12 := h.W 399 410 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p5q43 (h : Row 5 43 r B) : Cost 5 43 r B := by
  apply h.collect 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=7) (d:=19) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=3) (t:=43) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=5) (t:=11) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs3 := h.atom (s:=7) (t:=19) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw6 := h.W 19 21 (by decide) (by decide)
  have hw8 := h.W 43 57 (by decide) (by decide)
  have hw9 := h.W 55 57 (by decide) (by decide)
  have hw10 := h.W 129 133 (by decide) (by decide)
  have hw11 := h.W 399 430 (by decide) (by decide)
  have hw12 := h.W 399 430 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p7q17 (h : Row 7 17 r B) : Cost 7 17 r B := by
  apply h.collect 17 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=5) (d:=13) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=3) (t:=7) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=3) (t:=7) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs3 := h.atom (s:=13) (t:=17) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw4 := h.W 7 9 (by decide) (by decide)
  have hw9 := h.W 35 39 (by decide) (by decide)
  have hw10 := h.W 63 65 (by decide) (by decide)
  have hw11 := h.W 195 238 (by decide) (by decide)
  have hw12 := h.W 221 238 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p7q29 (h : Row 7 29 r B) : Cost 7 29 r B := by
  apply h.collect 7 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=11) (d:=11) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=7) (t:=17) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=13) (t:=31) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw4 := h.W 11 13 (by decide) (by decide)
  have hw5 := h.W 15 17 (by decide) (by decide)
  have hw6 := h.W 29 31 (by decide) (by decide)
  have hw7 := h.W 29 33 (by decide) (by decide)
  have hw8 := h.W 119 121 (by decide) (by decide)
  have hw9 := h.W 363 406 (by decide) (by decide)
  have hw10 := h.W 403 406 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q37 (h : Row 3 37 r B) : Cost 3 37 r B := by
  apply h.collect 3 3 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=5) (d:=13) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=3) (t:=7) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=3) (t:=23) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs3 := h.atom (s:=3) (t:=73) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs4 := h.atom (s:=5) (t:=13) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw8 := h.W 13 15 (by decide) (by decide)
  have hw9 := h.W 21 23 (by decide) (by decide)
  have hw10 := h.W 37 39 (by decide) (by decide)
  have hw11 := h.W 37 39 (by decide) (by decide)
  have hw12 := h.W 37 65 (by decide) (by decide)
  have hw13 := h.W 69 73 (by decide) (by decide)
  have hw14 := h.W 195 222 (by decide) (by decide)
  have hw15 := h.W 195 222 (by decide) (by decide)
  have hw16 := h.W 219 222 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Row.p3q13
#print axioms A211384OddTriple.Weighted.Row.p3q31
#print axioms A211384OddTriple.Weighted.Row.p3q97
#print axioms A211384OddTriple.Weighted.Row.p5q23
#print axioms A211384OddTriple.Weighted.Row.p5q41
#print axioms A211384OddTriple.Weighted.Row.p5q43
#print axioms A211384OddTriple.Weighted.Row.p7q17
#print axioms A211384OddTriple.Weighted.Row.p7q29
#print axioms A211384OddTriple.Weighted.Row.p3q37
