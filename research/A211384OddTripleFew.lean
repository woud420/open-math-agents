import A211384OddTripleMany

/-!
# Repeated prime scales suffice at ten small pairs
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

theorem Row.p3q5 (h : Row 3 5 r B) (he : ¬Repeated 3 5 r B) : Cost 3 5 r B := by
  apply h.collect 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=7) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.T he 5 1 (by decide) (by decide) (by decide)
  have hw7 := h.W 21 30 (by decide) (by decide)
  have hw8 := h.W 25 30 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q11 (h : Row 3 11 r B) (he : ¬Repeated 3 11 r B) : Cost 3 11 r B := by
  apply h.collect 9 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.T he 3 1 (by decide) (by decide) (by decide)
  have hs1 := h.T he 3 5 (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=3) (t:=19) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs3 := h.atom (s:=5) (t:=13) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw8 := h.W 11 13 (by decide) (by decide)
  have hw9 := h.W 11 15 (by decide) (by decide)
  have hw10 := h.W 11 15 (by decide) (by decide)
  have hw12 := h.W 45 66 (by decide) (by decide)
  have hw13 := h.W 57 66 (by decide) (by decide)
  have hw14 := h.W 65 66 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q17 (h : Row 3 17 r B) (he : ¬Repeated 3 17 r B) : Cost 3 17 r B := by
  apply h.collect 7 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.T he 3 1 (by decide) (by decide) (by decide)
  have hs1 := h.T he 3 7 (by decide) (by decide) (by decide)
  have hs2 := h.T he 3 11 (by decide) (by decide) (by decide)
  have hs3 := h.atom (s:=3) (t:=5) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs4 := h.atom (s:=3) (t:=11) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs6 := h.atom (s:=5) (t:=19) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw10 := h.W 9 11 (by decide) (by decide)
  have hw13 := h.W 17 19 (by decide) (by decide)
  have hw14 := h.W 17 21 (by decide) (by decide)
  have hw15 := h.W 17 21 (by decide) (by decide)
  have hw16 := h.W 17 25 (by decide) (by decide)
  have hw19 := h.W 63 102 (by decide) (by decide)
  have hw20 := h.W 75 102 (by decide) (by decide)
  have hw21 := h.W 95 102 (by decide) (by decide)
  have hw22 := h.W 99 102 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q19 (h : Row 3 19 r B) (he : ¬Repeated 3 19 r B) : Cost 3 19 r B := by
  apply h.collect 7 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.T he 3 1 (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=3) (t:=5) (d:=7) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=3) (t:=11) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs3 := h.atom (s:=5) (t:=7) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw6 := h.W 9 11 (by decide) (by decide)
  have hw8 := h.W 19 21 (by decide) (by decide)
  have hw9 := h.W 19 21 (by decide) (by decide)
  have hw10 := h.W 33 35 (by decide) (by decide)
  have hw11 := h.W 105 114 (by decide) (by decide)
  have hw12 := h.W 105 114 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q23 (h : Row 3 23 r B) (he : ¬Repeated 3 23 r B) : Cost 3 23 r B := by
  apply h.collect 9 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.T he 3 1 (by decide) (by decide) (by decide)
  have hs1 := h.T he 5 5 (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=7) (t:=19) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw4 := h.W 5 7 (by decide) (by decide)
  have hw7 := h.W 23 25 (by decide) (by decide)
  have hw8 := h.W 23 25 (by decide) (by decide)
  have hw9 := h.W 125 138 (by decide) (by decide)
  have hw10 := h.W 133 138 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q29 (h : Row 3 29 r B) (he : ¬Repeated 3 29 r B) : Cost 3 29 r B := by
  apply h.collect 27 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.T he 3 1 (by decide) (by decide) (by decide)
  have hs2 := h.T he 3 3 (by decide) (by decide) (by decide)
  have hs3 := h.atom (s:=3) (t:=5) (d:=11) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs4 := h.atom (s:=5) (t:=11) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw8 := h.W 11 15 (by decide) (by decide)
  have hw10 := h.W 29 33 (by decide) (by decide)
  have hw11 := h.W 29 33 (by decide) (by decide)
  have hw13 := h.W 165 174 (by decide) (by decide)
  have hw14 := h.W 165 174 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p5q11 (h : Row 5 11 r B) (he : ¬Repeated 5 11 r B) : Cost 5 11 r B := by
  apply h.collect 11 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.T he 3 9 (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=3) (t:=11) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.atom (s:=3) (t:=11) (d:=3) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs3 := h.T he 5 1 (by decide) (by decide) (by decide)
  have hw8 := h.W 23 27 (by decide) (by decide)
  have hw9 := h.W 25 27 (by decide) (by decide)
  have hw11 := h.W 81 110 (by decide) (by decide)
  have hw12 := h.W 99 110 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p5q13 (h : Row 5 13 r B) (he : ¬Repeated 5 13 r B) : Cost 5 13 r B := by
  apply h.collect 13 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=7) (d:=5) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.T he 5 1 (by decide) (by decide) (by decide)
  have hs3 := h.T he 5 5 (by decide) (by decide) (by decide)
  have hw7 := h.W 13 15 (by decide) (by decide)
  have hw10 := h.W 27 35 (by decide) (by decide)
  have hw11 := h.W 105 130 (by decide) (by decide)
  have hw12 := h.W 125 130 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p5q17 (h : Row 5 17 r B) (he : ¬Repeated 5 17 r B) : Cost 5 17 r B := by
  apply h.collect 15 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₀ := h.bound
  have hs0 := h.atom (s:=3) (t:=5) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 := h.atom (s:=5) (t:=31) (d:=1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 := h.T he 7 3 (by decide) (by decide) (by decide)
  have hw6 := h.W 17 21 (by decide) (by decide)
  have hw7 := h.W 17 21 (by decide) (by decide)
  have hw9 := h.W 147 170 (by decide) (by decide)
  have hw10 := h.W 155 170 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.p3q7 (h : Row 3 7 r B) (he : ¬Repeated 3 7 r B) : Cost 3 7 r B := by
  have hr := h.hr.pos
  have hn := low_double (by omega : 7 ≤ 3*7*r) h.hv
  let z := 2*((7*r+4)/10)+1
  have hz : 7*r≤5*z ∧ 17*z≤24*r ∧ r≤z ∧ ¬2∣z := by unfold z;omega
  have hz' : 5*(5*z)<2*(3*7*r) := by omega
  apply h.pay (x:=z) (y:=3*r) hz.2.2.1 (by omega) (by omega) (by omega) (by omega)
    (e:=2) (L:=4) (by decide) (by decide) (by decide)
  have h₁ := h.T he 3 1 (by decide) (by decide) (by decide)
  have h₂ := h.T he 3 3 (by decide) (by decide) (by decide)
  have h₀ : mult 5 z ≤ B*mult 5 (5*z) := by
    by_contra! hh
    exact he ⟨5,z,by decide,hz.2.2.2,hz.2.2.1,
      .inr ⟨rfl,rfl,hz.1,hz.2.1⟩,hz',hh⟩
  have h₃ := bound_log (by decide : 0<5) (by decide) (by omega : 0<z) h.hb h₀
  have h₄ : w r 7 ≤ Real.log (a (5*z) : ℝ) :=
    Real.log_le_log (by exact_mod_cast h.wp (by decide : 0<7))
      (by exact_mod_cast increasing.monotone hz.1)
  have h₅ : Real.log (a (5*(5*z)) : ℝ) ≤ w r 42 :=
    Real.log_le_log (by exact_mod_cast pos _ (show 0<5*(5*z) by omega))
      (by exact_mod_cast increasing.monotone (show 5*(5*z)≤42*r by omega))
  have h₆ := h.W 27 42 (by decide) (by decide)
  have h₇ := h.bound
  change w r 3 ≤ _
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.reduceAdd] at *
  linarith

theorem Row.ten (h : Row p q r B) (he : ¬Repeated p q r B)
    (hx : Exceptional p q) : Cost p q r B := by
  rcases hx with ⟨rfl,hx⟩|⟨rfl,hx⟩
  · rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.p3q5 he
    · exact h.p3q7 he
    · exact h.p3q11 he
    · exact h.p3q17 he
    · exact h.p3q19 he
    · exact h.p3q23 he
    exact h.p3q29 he
  rcases hx with rfl|rfl|rfl
  · exact h.p5q11 he
  · exact h.p5q13 he
  exact h.p5q17 he


end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Row.ten
#print axioms A211384OddTriple.Weighted.Row.p3q5
#print axioms A211384OddTriple.Weighted.Row.p3q11
#print axioms A211384OddTriple.Weighted.Row.p3q17
#print axioms A211384OddTriple.Weighted.Row.p3q19
#print axioms A211384OddTriple.Weighted.Row.p3q23
#print axioms A211384OddTriple.Weighted.Row.p3q29
#print axioms A211384OddTriple.Weighted.Row.p5q11
#print axioms A211384OddTriple.Weighted.Row.p5q13
#print axioms A211384OddTriple.Weighted.Row.p5q17
