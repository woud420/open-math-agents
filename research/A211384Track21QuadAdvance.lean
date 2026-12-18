import A211384Track21QuadHalf
import A211384Track21CoreFar

/-!
# Uniform growth to seven halves of a large argument
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}

open A211384GreedyTable.Fifth
set_option exponentiation.threshold 5000
set_option maxHeartbeats 200000000

private theorem half_q3 {xs : List ℕ} (hu : 0<u ∧ u≤5000000)
    (hm : 0< m ∧ m≤3*u)
    (hc : ∀ i ∈ xs, 0< i ∧ i≤5000000 ∧ i∣m)
    (hb : 0<readTerm u ∧ 2^1100*readTerm u<jointRead xs) :
    2^1100< mult 3 u := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a u)
  rw [←mult_eq,←readTerm_eq hu.1 hu.2 hb.1.ne']
  exact hb.2.trans_le ((Nat.le_of_dvd (pos _ hm.1)
    (jointRead_dvd hc ((Nat.zero_le _).trans_lt hb.2))).trans (increasing.monotone hm.2))


private theorem extra_q3 :
    2^1100< mult 3 2900000 ∧ 2^1100< mult 3 3500000 := by
  constructor
  · exact half_q3 (m:=8568000) (xs:=[4284000,2856000,1713600,1224000,504000])
      (by decide) (by decide) (by decide) (by decide +kernel)
  · exact half_q3 (m:=9603000) (xs:=[4801500,3201000,1920600,873000,99000])
      (by decide) (by decide) (by decide) (by decide +kernel)

private theorem advance (hx : 1<x) (hu : 2^1100< mult 3 x)
    (hj : 0<k) (ha : n≤k*x) (hb : 6*(k*x)≤7*n)
    (he : ¬Decrease N) (hn : 4*n<N)
    (hy : 7*n≤2*y) : 2^1100*a n<a y := by
  have h₀ := mono_product he (by decide : 0<3) hx hj (.inl (by decide))
    (by rw [mul_assoc];omega)
  have h₁ := Nat.mul_lt_mul_of_pos_right (hu.trans_le h₀)
    (pos _ (by have := Nat.le_mul_of_pos_left x hj;omega : 0<k*x))
  rw [←mult_eq] at h₁
  exact (Nat.mul_le_mul_left _ (increasing.monotone ha)).trans_lt
    (h₁.trans_le (increasing.monotone (by omega)))

theorem seven_halves (he : ¬Decrease N) (hn : 4*n<N)
    (hl : 5000000≤n) (hy : 7*n≤2*y) : 2^1100*a n<a y := by
  obtain ⟨a,b,c⟩ := anchors_q3
  obtain ⟨d,e⟩ := extra_q3
  by_cases h : n≤5800000
  · exact advance (by decide) d (by decide : 0<2) h (by omega) he hn hy
  by_cases h : n≤6000000
  · exact advance (by decide) a (by decide : 0<2) h (by omega) he hn hy
  by_cases h : n≤7000000
  · exact advance (by decide) e (by decide : 0<2) h (by omega) he hn hy
  by_cases h : n≤8000000
  · exact advance (by decide) b (by decide : 0<2) h (by omega) he hn hy
  by_cases h : n≤9240000
  · exact advance (by decide) c (by decide : 0<2) h (by omega) he hn hy
  by_cases h : n≤10500000
  · exact advance (by decide) e (by decide : 0<3) h (by omega) he hn hy
  by_cases h : n≤12000000
  · exact advance (by decide) a (by decide : 0<4) h (by omega) he hn hy
  by_cases h : n≤14000000
  · exact advance (by decide) e (by decide : 0<4) h (by omega) he hn hy
  by_cases h : n≤16000000
  · exact advance (by decide) b (by decide : 0<4) h (by omega) he hn hy
  by_cases h : n≤18480000
  · exact advance (by decide) c (by decide : 0<4) h (by omega) he hn hy
  exact advance (by decide) a (Nat.succ_pos (n/3000000)) (by omega) (by omega) he hn hy

end A211384Track20
#print axioms A211384Track20.seven_halves
