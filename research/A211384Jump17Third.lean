import A211384Jump17Specific

/-!
# A larger tripling threshold and upper bounds on small complementary rows
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 16000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y k C H i : ℕ}

set_option maxHeartbeats 80000000 in
theorem triple_floor (hd : 60000≤d) (hu : d≤1664100) :
    2^148 ≤ mult 3 d := by
  have h : 2^148*a d < a (3*d) := triCover_sound
    (xs:=[69629,70979,87329,111719,164723,263339,541631,1165289,1664100])
    (by decide +kernel) hd hu
  rw [mult_eq] at h
  exact (Nat.lt_of_mul_lt_mul_right h).le

theorem aggregate : 2^148*a 60000^4 ≤ a 1664100 := by
  rw [←table_eq _ (by decide) (by decide),←table_eq 1664100 (by decide) (by decide)]
  decide +kernel

theorem aggregate_small : 2^36*(a 12000^2*a 60000) ≤ a 1664100 := by
  rw [←table_eq _ (by decide) (by decide),←table_eq 60000 (by decide) (by decide),
    ←table_eq 1664100 (by decide) (by decide)]
  decide +kernel

theorem small_bound : a 12000 ≤ 2^110 := by
  rw [←table_eq _ (by decide) (by decide)]
  decide +kernel

private def cover (k C i : ℕ) : List ℕ → Bool
  | [] => decide (12000 ≤ k*i)
  | j::tail => decide (0< i ∧ i≤j ∧ 0<k ∧ k*j<12000 ∧ table5 (k*j)≤C*table5 i) &&
       cover k C (j+1) tail

private theorem cover_sound {xs : List ℕ} (hc : cover k C i xs=true) (hl : i≤d)
    (hu : k*d<12000) : a (k*d)≤C*a d := by
  induction xs generalizing i with
  | nil =>
    have := of_decide_eq_true (show decide (12000 ≤ k*i)=true from hc)
    have := Nat.mul_le_mul_left k hl
    omega
  | cons j xs ih =>
    rw [cover,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hi,hij,hk,hj,hs⟩,hc⟩ := hc
    by_cases h : d≤j
    · have : j≤k*j := Nat.le_mul_of_pos_left _ hk
      rw [table_eq (k*j) (by omega) (by omega),table_eq i (by omega) (by omega)] at hs
      exact (increasing.monotone (Nat.mul_le_mul_left k h)).trans
        (hs.trans (Nat.mul_le_mul_left _ (increasing.monotone hl)))
    exact ih hc (by omega)

theorem three_cap (hd : 0<d) (hu : 3*d<12000) : mult 3 d≤2^55 := by
  have h := cover_sound (C:=2^55) (xs:=[779,2709,3999]) (by decide +kernel) hd hu
  rw [mult_eq] at h
  exact Nat.le_of_mul_le_mul_right h (pos _ hd)

theorem five_cap (hd : 0<d) (hu : 5*d<12000) : mult 5 d≤2^55 := by
  have h := cover_sound (C:=2^55) (xs:=[467,1221,1805,2242,2375,2399]) (by decide +kernel) hd hu
  rw [mult_eq] at h
  exact Nat.le_of_mul_le_mul_right h (pos _ hd)

theorem seven_cap (hd : 0<d) (hu : 7*d<12000) : mult 7 d≤2^63 := by
  have h := cover_sound (C:=2^63) (xs:=[419,1158,1601,1714]) (by decide +kernel) hd hu
  rw [mult_eq] at h
  exact Nat.le_of_mul_le_mul_right h (pos _ hd)

end A211384Jump17
#print axioms A211384Jump17.triple_floor
#print axioms A211384Jump17.aggregate
#print axioms A211384Jump17.aggregate_small
#print axioms A211384Jump17.three_cap
#print axioms A211384Jump17.five_cap
#print axioms A211384Jump17.seven_cap
