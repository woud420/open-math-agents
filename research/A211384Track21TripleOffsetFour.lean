import A211384Track21TripleOffsetList

/-!
# Direct earlier term comparisons for the last three small divisors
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


theorem offset_compare (hz : 0<z ∧ 2*z≤2500000) (ht : t≤u)
    (hy : 0<y ∧ y≤2*t ∧ y≤5000000) (hu : 0<u ∧ u≤5000000)
    (hc : 0<readTerm u ∧ 0<readTerm y ∧
      readTerm u*table5 (2*z)<readTerm y*table5 z) :
    mult 2 z< mult 2 t := by
  rw [readTerm_eq hu.1 hu.2 hc.1.ne',readTerm_eq hy.1 hy.2.2 hc.2.1.ne',
    table_eq (2*z) (by omega) hz.2,table_eq z hz.1 (by omega)] at hc
  have h₀ := (Nat.mul_le_mul_right _ (increasing.monotone ht)).trans_lt
    (hc.2.2.trans_le (Nat.mul_le_mul_right _ (increasing.monotone hy.2.1)))
  rw [mul_comm (a t),mult_eq 2 z,mult_eq 2 t,mul_right_comm (mult 2 t)] at h₀
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h₀)

set_option maxHeartbeats 160000000 in
theorem First.double_square_four (h : First 2 q (q^2)) (hu : q^2≤1250000) :
    q=641 ∨ q=857 ∨ q=929 ∨ q=1097 := by
  rcases h.double_square_list hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · have h₀ := h.transfer_power (by decide : 1<2343752)
      (by decide : 351*2343752=937*(937^2)-1) (.inr (by decide))
    exact (h₀.1.not_ge (offset_compare (u:=2343752) (y:=4687500) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)).le).elim
  · have h₀ := h.transfer_power (by decide : 1<2184016)
      (by decide : 427*2184016=977*(977^2)-1) (.inr (by decide))
    exact (h₀.1.not_ge (offset_compare (u:=2184016) (y:=4368000) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)).le).elim
  · have h₀ := h.transfer_power (by decide : 1<2629432)
      (by decide : 439*2629432=1049*(1049^2)-1) (.inr (by decide))
    exact (h₀.1.not_ge (offset_compare (u:=2630000) (y:=5000000) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)).le).elim
  exact .inr (.inr (.inr rfl))

end A211384Track20
#print axioms A211384Track20.offset_compare
#print axioms A211384Track20.First.double_square_four
