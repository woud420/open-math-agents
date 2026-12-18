import A211384Track21TriplePower
import A211384Track21QuadAdvance

/-!
# The comparison with four times a neighboring term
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

private theorem shifted_q4 (hi : 0< i ∧ i≤5000000) (hj : 0<4*(y+1) ∧ 4*(y+1)≤5000000)
    (ht : i≤t) (hu : t≤y)
    (hc : 0<readTerm i ∧ 0<readTerm (4*(y+1)) ∧ readTerm (4*(y+1))≤2^1100*readTerm i) :
    a (4*(t+1))≤2^1100*a t := by
  rw [readTerm_eq hi.1 hi.2 hc.1.ne',readTerm_eq hj.1 hj.2 hc.2.1.ne'] at hc
  exact (increasing.monotone (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hu))).trans
    (hc.2.2.trans (Nat.mul_le_mul_left _ (increasing.monotone ht)))

theorem shifted_early (hl : 625000≤t) (hu : t<1250000) :
    a (4*(t+1))≤2^1100*a t := by
  by_cases hb : t≤964124
  · exact shifted_q4 (by decide) (by decide) hl hb (by decide +kernel)
  by_cases hc : t≤1148624
  · exact shifted_q4 (i:=964125) (by decide) (by decide) (by omega) hc (by decide +kernel)
  exact shifted_q4 (i:=1148625) (y:=1249999) (by decide) (by decide) (by omega) (by omega)
    (by decide +kernel)

private theorem advance₄ (hx : 1<x) (hu : 2^1100< mult 3 x)
    (hj : 0<k) (ha : n≤k*x) (hb : 3*(k*x)≤y)
    (he : ¬Decrease N) (hn : y<N) :
    2^1100*a n<a y := by
  have h₀ := mono_product he (by decide : 0<3) hx hj (.inl (by decide))
    (by rw [mul_assoc];omega)
  have h₁ := Nat.mul_lt_mul_of_pos_right (hu.trans_le h₀)
    (pos _ (Nat.mul_pos hj (by omega : 0<x)))
  rw [←mult_eq] at h₁
  exact (Nat.mul_le_mul_left _ (increasing.monotone ha)).trans_lt
    (h₁.trans_le (increasing.monotone hb))

theorem shifted_late (he : ¬Decrease N) (hn : 4*n<N)
    (hl : 3125000≤n) (hy : 39*n≤10*y) : 2^1100*a n<a y := by
  by_cases hu : 5000000≤n
  · exact seven_halves he hn hu (by omega)
  by_cases h : n≤4000000
  · have h₀ := advance₄ (by decide) anchors_q3.2.1 (by decide : 0<1)
      h (by decide : 3*(1*4000000)≤12000000) he (by omega)
    exact h₀.trans_le (increasing.monotone (by omega))
  by_cases h : n≤4620000
  · have h₀ := advance₄ (by decide) anchors_q3.2.2 (by decide : 0<1)
      h (by decide : 3*(1*4620000)≤13860000) he (by omega)
    exact h₀.trans_le (increasing.monotone (by omega))
  have h₀ := advance₄ (by decide) anchors_q3.1 (by decide : 0<2)
    (by omega : n≤2*3000000) (by decide : 3*(2*3000000)≤18000000) he (by omega)
  exact h₀.trans_le (increasing.monotone (by omega))

theorem shifted_compare (he : ¬Decrease N) (hn : 4*(p*z)<N)
    (hl : 3125000≤p*z) (hz : 625000≤z) (hu : z<1250000)
    (ht : 4*(z-1)≤t) (ht' : t≤4*(z+1)) :
    mult p z< mult p t := by
  have h₀ : 39*(p*z)≤10*(p*t) := by
    rw [mul_left_comm,mul_left_comm 10]
    exact Nat.mul_le_mul_left p (by omega)
  have h₁ := shifted_late he hn hl h₀
  have h₂ := (increasing.monotone ht').trans (shifted_early hz hu)
  rw [mult_eq p z,mult_eq p t,mul_left_comm] at h₁
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left _ h₂).trans_lt h₁)

end A211384Track20
#print axioms A211384Track20.shifted_early
#print axioms A211384Track20.shifted_late
#print axioms A211384Track20.shifted_compare
