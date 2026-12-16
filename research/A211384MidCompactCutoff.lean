import A211384MidCompactFour

/-!
# Every surviving odd prime exceeds the half table
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

private theorem short_read (hi : 0< i) (hu : u≤2500000) (hl : i≤q) (hq : q≤u)
    (hv : readTerm (2*u)≠0 ∧ readTerm (2*u) ≤ 2^B*table5 i) :
    expense 2 q ≤ 2^B := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.lcm_pos (pos _ (by decide : 0<2)) (pos _ (by omega : 0<q)))
  have hh := hv.2
  rw [readTerm_eq (by omega) (by omega) hv.1,table_eq _ hi (by omega)] at hh
  rw [expense_eq (by decide) (by omega),mul_comm _ (2^B)]
  exact (increasing.monotone (Nat.mul_le_mul_left 2 hq)).trans (hh.trans
    (Nat.mul_le_mul_left _ ((increasing.monotone hl).trans (Nat.le_of_dvd
      (Nat.lcm_pos (pos _ (by decide : 0<2)) (pos _ (by omega : 0<q))) (Nat.dvd_lcm_right ..)))))


private theorem first_cutoff (hq : q.Prime) (hr : r.Prime)
    (hqr : q≤r) (hq₀ : 2<q)
    (he : ¬Decrease (2*(2*q*r))) (hv : mult 2 (2*q*r)=2) :
    33000<q := by
  have h₀ : 8645≤q := by
    by_contra! h
    exact exclude_bands Nat.prime_two hq hr hq₀ hv he (.inl ⟨rfl,by omega⟩)
  have hn : 55000000≤q*r := by
    have := Nat.mul_le_mul h₀ (h₀.trans hqr)
    omega
  have hl := even_146 hq hr (by omega) hn he hv
  have hp := common_pos (by decide : 0<2) q hr.pos
  by_contra! h
  have h₁ : expense 2 q ≤ 2^146 := short_read (by decide) (by decide) h₀ h (by decide +kernel)
  have h₂ := (cost_le (by decide : 0<2) hq.pos r).trans h₁
  omega

theorem even_above_table (hq : q.Prime) (hr : r.Prime)
    (hqr : q≤r) (hq₀ : 2<q)
    (he : ¬Decrease (2*(2*q*r))) (hv : mult 2 (2*q*r)=2) :
    2500000<q := by
  have h₀ : 33001≤q := first_cutoff hq hr hqr hq₀ he hv
  have hn : 1066965900≤q*r := by
    have := Nat.mul_le_mul h₀ (h₀.trans hqr)
    omega
  have hl := even_636 hq hr (by omega) hn he hv
  have hp := common_pos (by decide : 0<2) q hr.pos
  by_contra! h
  have h₁ : expense 2 q ≤ 2^636 := by
    by_cases h₂ : q≤377750
    · exact short_read (by decide) (by decide) h₀ h₂ (by decide +kernel)
    by_cases h₃ : q≤937500
    · exact short_read (by decide : 0<377751) (by decide) (by omega) h₃ (by decide +kernel)
    by_cases h₄ : q≤1354750
    · exact short_read (by decide : 0<937501) (by decide) (by omega) h₄ (by decide +kernel)
    by_cases h₅ : q≤1714000
    · exact short_read (by decide : 0<1354751) (by decide) (by omega) h₅ (by decide +kernel)
    by_cases h₆ : q≤2057500
    · exact short_read (by decide : 0<1714001) (by decide) (by omega) h₆ (by decide +kernel)
    by_cases h₇ : q≤2297250
    · exact short_read (by decide : 0<2057501) (by decide) (by omega) h₇ (by decide +kernel)
    by_cases h₈ : q≤2344750
    · exact short_read (by decide : 0<2297251) (by decide) (by omega) h₈ (by decide +kernel)
    exact short_read (by decide : 0<2344751) (by decide) (by omega) h (by decide +kernel)
  have h₂ := (cost_le (by decide : 0<2) hq.pos r).trans h₁
  omega

end A211384Short.Mid
#print axioms A211384Short.Mid.even_above_table
