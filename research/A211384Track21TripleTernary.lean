import A211384Track21TripleFit

/-!
# Lower bounds for first ternary and quinary decreases
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


set_option exponentiation.threshold 5000
set_option maxHeartbeats 200000000

theorem seed_three_630 : a (3*224000)≤2^630*a 120890 := by
  rw [←table_eq _ (by decide) (by decide),←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem TopBase.ternary_87 (h : TopBase 3 q z) (hq : 87≤q) : 1250000<z := by
  have hz := h.ternary_floor
  have h₀ := (by decide : 9200000≤87*120890).trans (Nat.mul_le_mul hq hz)
  have hn : 3*(q*z)≤3*q*z := le_of_eq (mul_assoc ..).symm
  by_contra! hu
  by_cases hl : 19470000≤q*z
  · exact (boosted_late h.prior hn hl).not_ge (h.hd.le.trans (early_q3 (by omega) hu))
  have ht : z≤224000 := by have := Nat.mul_le_mul_right z hq;omega
  have h₁ := (increasing.monotone (Nat.mul_le_mul_left 3 ht)).trans
    (seed_three_630.trans (Nat.mul_le_mul_left _ (increasing.monotone hz)))
  rw [mult_eq] at h₁
  exact (eleven_low h.prior hn h₀).not_ge (h.hd.le.trans
    (Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega))))

theorem seed_five_1100 : a (5*157000)≤2^1100*a 142643 := by
  rw [←table_eq _ (by decide) (by decide),←table_eq _ (by decide) (by decide)]
  decide +kernel

theorem First.five_87 (h : First 5 q z) (hq : 87≤q) : 1298000<z := by
  have hz : 142643≤z := h.five_floor le_rfl (by omega)
  have h₀ := (by decide : 2500000≤87*142643).trans (Nat.mul_le_mul hq hz)
  have hn : 4*(q*z)<5*q*z := by rw [mul_assoc];omega
  have h₁ := increasing.monotone (show 4*(q*z)≤5*(q*z) by omega)
  rw [mult_eq,mult_eq 5] at h₁
  have h₂ := (Nat.le_of_mul_le_mul_right h₁ (pos _ (by omega : 0<q*z))).trans_lt h.hd
  have h₃ := Nat.mul_lt_mul_of_pos_right h₂ (pos _ (by omega : 0<z))
  rw [←mult_eq 5 z] at h₃
  by_contra! hu
  by_cases hl : 13650000≤q*z
  · have hz' : 1000000<z := by
      by_contra! hh
      exact h₃.not_ge ((small_five (by omega) hh).trans
        (Nat.mul_le_mul_right _ (large_four h.prior hn.le hl).le))
    have hl' := (by decide : 8*4867500<87*1000000).trans_le (Nat.mul_le_mul hq hz'.le)
    exact h.five_anchor (by decide : 0<1622500) (by omega) hl' (by decide) (by decide)
      (five_seed.trans (Nat.mul_le_mul_left _ (increasing.monotone hz'.le)))
  have ht : z≤157000 := by have := Nat.mul_le_mul_right z hq;omega
  exact h₃.not_ge ((increasing.monotone (Nat.mul_le_mul_left 5 ht)).trans
    (seed_five_1100.trans (Nat.mul_le_mul (far_q4 h.prior hn h₀).le (increasing.monotone hz))))

theorem First.odd_87 (h : First p q z) (hp : 3≤p) (hq : p≤q) (hl : 87≤q)
    (ht : p=3 → TopBase p q z) : 1250000<z := by
  by_cases he : p=3
  · subst p
    exact (ht rfl).ternary_87 hl
  by_cases he' : p=5
  · subst p
    have := h.five_87 hl
    omega
  have := h.hp.eq_two_or_odd
  exact h.eleven_floor (by omega) hq hl

theorem First.odd_power_87 (h : First p q (q^i)) (hp : 3≤p) (hq : p≤q) (hl : 87≤q) :
    1250000<q^i := h.odd_87 hp hq hl (fun _ => h.power_top)

end A211384Track20
#print axioms A211384Track20.seed_three_630
#print axioms A211384Track20.TopBase.ternary_87
#print axioms A211384Track20.seed_five_1100
#print axioms A211384Track20.First.five_87
#print axioms A211384Track20.First.odd_87
#print axioms A211384Track20.First.odd_power_87
