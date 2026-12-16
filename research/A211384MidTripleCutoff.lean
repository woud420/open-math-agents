import A211384MidTripleNine

/-!
# A seven-digit lower bound for the second prime at triples containing three
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

private theorem short_read (hi : 0< i) (hu : 3*u≤5000000) (hl : i≤q) (hq : q≤u)
    (hv : readTerm (3*u)≠0 ∧ readTerm (3*u) ≤ 2^B*table5 i) :
    expense 3 q ≤ 2^B := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.lcm_pos (pos _ (by decide : 0<3)) (pos _ (by omega : 0<q)))
  have hh := hv.2
  rw [readTerm_eq (by omega) (by omega) hv.1,table_eq _ hi (by omega)] at hh
  rw [expense_eq (by decide) (by omega),mul_comm _ (2^B)]
  exact (increasing.monotone (Nat.mul_le_mul_left 3 hq)).trans (hh.trans
    (Nat.mul_le_mul_left _ ((increasing.monotone hl).trans (Nat.le_of_dvd
      (Nat.lcm_pos (pos _ (by decide : 0<3)) (pos _ (by omega : 0<q))) (Nat.dvd_lcm_right ..)))))

theorem triple_cutoff (hq : q.Prime) (hr : r.Prime)
    (hqr : q≤r) (hq₀ : 3<q)
    (he : ¬Decrease (2*(3*q*r))) (hv : mult 2 (3*q*r)=2) :
    1666666<q := by
  have h₀ : 4074≤q := by
    by_contra! h
    exact exclude_bands Nat.prime_three hq hr hq₀ hv he (.inr (.inl ⟨rfl,by omega⟩))
  have hp := common_pos (by decide : 0<3) q hr.pos
  have hm := cost_le (by decide : 0<3) hq.pos r
  have h₁ : 10388≤q := by
    have hn : 15000000≤q*r := by
      have := Nat.mul_le_mul h₀ (h₀.trans hqr)
      omega
    have hl := triple_96 hq hr h₀ hn he hv
    by_contra! h
    have ht : expense 3 q ≤ 2^96 :=
      short_read (by decide) (by decide) h₀ (by omega : q≤10387) (by decide +kernel)
    omega
  have h₂ : 37940≤q := by
    have hn : 75000000≤q*r := by
      have := Nat.mul_le_mul h₁ (h₁.trans hqr)
      omega
    have hl := triple_219 hq hr h₀ hn he hv
    by_contra! h
    have ht : expense 3 q ≤ 2^219 :=
      short_read (by decide) (by decide) h₁ (by omega : q≤37939) (by decide +kernel)
    omega
  have h₃ : 38601≤q := by
    have hn : 75000000≤q*r := by
      have := Nat.mul_le_mul h₂ (h₂.trans hqr)
      omega
    have hl := triple_219 hq hr h₀ hn he hv
    by_contra! h
    have ht : expense 3 q ≤ 2^219 :=
      short_read (by decide) (by decide) h₂ (by omega : q≤38600) (by decide +kernel)
    omega
  have hn : 1480479000≤q*r := by
    have := Nat.mul_le_mul h₃ (h₃.trans hqr)
    omega
  have hl := triple_914 hq hr h₀ hn he hv
  by_contra! h
  have ht : expense 3 q ≤ 2^914 := by
    by_cases u0 : q≤493639
    · exact short_read (by decide : 0<38601) (by decide) (by omega) u0 (by decide +kernel)
    by_cases u1 : q≤949500
    · exact short_read (by decide : 0<493640) (by decide) (by omega) u1 (by decide +kernel)
    by_cases u2 : q≤1291000
    · exact short_read (by decide : 0<949501) (by decide) (by omega) u2 (by decide +kernel)
    by_cases u3 : q≤1505000
    · exact short_read (by decide : 0<1291001) (by decide) (by omega) u3 (by decide +kernel)
    by_cases u4 : q≤1610000
    · exact short_read (by decide : 0<1505001) (by decide) (by omega) u4 (by decide +kernel)
    exact short_read (by decide : 0<1610001) (by decide) (by omega) h (by decide +kernel)
  omega

end A211384Short.Mid
#print axioms A211384Short.Mid.triple_cutoff
