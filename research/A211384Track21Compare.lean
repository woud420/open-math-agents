import A211384Track21Size
import A211384Track21Strict

/-!
# Comparing a quotient with earlier values beyond the term table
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

def ceilRows (k C i m : ℕ) : List ℕ → Bool
  | [] => decide (m< i)
  | j::tail => decide (0< i ∧ i≤j ∧ i≤2500000 ∧ 0<k*j ∧ k*j≤5000000 ∧
      0<readTerm (k*j) ∧ readTerm (k*j)≤C*table5 i) && ceilRows k C (j+1) m tail

theorem ceilRows_sound {xs : List ℕ} (hc : ceilRows k C i m xs=true) (hi : i≤y)
    (hm : y≤ m) : a (k*y)≤C*a y := by
  induction xs generalizing i with
  | nil => have := of_decide_eq_true (show decide (m< i)=true from hc);omega
  | cons j tail ih =>
    rw [ceilRows,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,_,hj,hs,ht,ha,hr⟩,hc⟩ := hc
    by_cases h : y≤j
    · rw [readTerm_eq hs ht ha.ne',table_eq i hp hj] at hr
      exact (increasing.monotone (Nat.mul_le_mul_left k h)).trans
        (hr.trans (Nat.mul_le_mul_left _ (increasing.monotone hi)))
    exact ih hc (by omega)

theorem beyond_compare {xs ds : List ℕ}
    (hu : 0<u ∧ u≤5000000) (hm : 0< m)
    (hc : ∀ i ∈ ds, 0< i ∧ i≤5000000 ∧ i∣m)
    (hb : 0<readTerm u ∧ C*readTerm u<jointRead ds)
    (hw : ceilRows k C 2 t xs=true) (hz : 2≤z)
    (ht : z≤t) (hy : y≤u) (hl : m≤k*y) :
    mult k z< mult k y := by
  have h₀ := ceilRows_sound hw hz ht
  rw [mult_eq k z] at h₀
  have h₁ := Nat.le_of_mul_le_mul_right h₀ (pos _ (by omega))
  have h₂ := Nat.le_of_dvd (pos _ hm)
    (jointRead_dvd hc ((Nat.zero_le _).trans_lt hb.2))
  rw [readTerm_eq hu.1 hu.2 hb.1.ne'] at hb
  have h₃ := (Nat.mul_le_mul h₁ (increasing.monotone hy)).trans_lt
    (hb.2.trans_le (h₂.trans (increasing.monotone hl)))
  rw [mult_eq k y] at h₃
  exact Nat.lt_of_mul_lt_mul_right h₃

theorem beyond_square {ds : List ℕ} (hu : 0<u ∧ u≤5000000) (hm : 0< m)
    (hc : ∀ i ∈ ds, 0< i ∧ i≤5000000 ∧ i∣m)
    (hb : 0<readTerm u ∧ readTerm u^2<jointRead ds)
    (hy : y≤u) (hl : m≤7*y) : a y^2<a (7*y) :=
  (Nat.pow_le_pow_left (increasing.monotone hy) 2).trans_lt
    ((joint_square hu hm hc hb).trans_le (increasing.monotone hl))

end A211384Track20
#print axioms A211384Track20.ceilRows_sound
#print axioms A211384Track20.beyond_compare
#print axioms A211384Track20.beyond_square
