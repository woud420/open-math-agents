import A211384Track21TripleSmallPrimes
import A211384Track21TripleOffsetFour

/-!
# First decreases with a square base built from the larger prime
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


theorem First.square_limit (h : First p q (q^2)) (hp : p≤q) (hu : q^2≤1250000) :
    (p=2 ∧ (q=641 ∨ q=857 ∨ q=929 ∨ q=1097)) ∨ (p=5 ∧ 1000<q) := by
  by_cases ht : p=2
  · subst p
    exact .inl ⟨rfl,h.double_square_four hu⟩
  by_cases ht' : p=3
  · subst p
    have hz := h.power_top.ternary_floor
    have hq : 162≤q := by
      by_contra! hh
      exact (by decide : 161^2<120890).not_ge
        (hz.trans (Nat.pow_le_pow_left (by omega : q≤161) 2))
    exact ((h.power_top.three_large hq).not_ge hu).elim
  have hp' := h.hp.two_le
  have ho := h.hp.eq_two_or_odd
  have hz : 142643≤q^2 := h.five_floor (by omega) hp
  have hq : 152≤q := by
    by_contra! hh
    exact (by decide : 151^2<142643).not_ge
      (hz.trans (Nat.pow_le_pow_left (by omega : q≤151) 2))
  have he : p=5 := by
    by_contra! hh
    exact (h.four_thirds_floor (by omega) hp hq).not_ge hu
  subst p
  right
  refine ⟨rfl,?_⟩
  by_contra! hh
  exact (h.five_large (by omega)).not_ge
    ((Nat.pow_le_pow_left hh 2).trans (by decide))

theorem First.square_base (h : First p q (q^2)) (hp : p≤q) :
    641≤q ∧ (p≠2 → 1000<q) ∧ (p≠2 → p≠5 → 1118<q) := by
  by_cases hq : 1118<q
  · omega
  have hu := (Nat.pow_le_pow_left (by omega : q≤1118) 2).trans
    (by decide : 1118^2≤1250000)
  have := h.square_limit hp hu
  omega

theorem First.large_base (h : First p q z) (hp : 3≤p) (hq : p≤q) (hl : 162≤q)
    (ht : p=3 → TopBase p q z) :
    1000000<z ∧ (p≠5 → 1250000<z) := by
  by_cases he : p=3
  · subst p
    have := (ht rfl).three_large hl
    omega
  by_cases he' : p=5
  · subst p
    exact ⟨h.five_large (by omega),by omega⟩
  have := h.hp.eq_two_or_odd
  have := h.four_thirds_floor (by omega) hq (by omega)
  omega

end A211384Track20
#print axioms A211384Track20.First.square_limit
#print axioms A211384Track20.First.square_base
#print axioms A211384Track20.First.large_base
