import A211384Track20FirstMinimum

/-!
# Comparison certificates extending to the five million checkpoint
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
def outerRows (k v u l m : ℕ) : List ℕ → Bool
  | [] => decide (m<l)
  | j::tail => decide (0<l ∧ l≤j ∧ j≤2500000 ∧ 0<k*l ∧ k*l≤5000000 ∧
      table5 (k*v)*table5 j≤readTerm (k*l)*table5 u) &&
      outerRows k v u (j+1) m tail

theorem outerRows_sound {l : ℕ} {xs : List ℕ} (hc : outerRows k v u l m xs=true)
    (hk : 0<k*v) (hv : k*v≤2500000) (hu : 0<u) (hh : u≤2500000)
    (hl : l≤y) (hm : y≤ m) :
    a (k*v)*a y≤a (k*y)*a u := by
  induction xs generalizing l with
  | nil => have := of_decide_eq_true (show decide (m<l)=true from hc);omega
  | cons j tail ih =>
    rw [outerRows,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,hj,hj',hr,hs,ht⟩,hc⟩ := hc
    by_cases h : y≤j
    · have hn := Nat.mul_pos (pos _ hk) (pos j (by omega))
      rw [table_eq _ hk hv,table_eq j (by omega) hj'] at ht
      have hq : readTerm (k*l)≠0 := by
        intro he
        rw [he,zero_mul] at ht
        omega
      rw [readTerm_eq hr hs hq,
        table_eq _ hu hh] at ht
      exact (Nat.mul_le_mul_left _ (increasing.monotone h)).trans (ht.trans
        (Nat.mul_le_mul_right _ (increasing.monotone (Nat.mul_le_mul_left k hl))))
    exact ih hc (by omega)

def compareOuter (k r m u : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => decide (m<r*u)
  | (v,js)::tail => decide (0<u ∧ u≤v ∧ u≤2500000 ∧ 0<k*v ∧ k*v≤2500000) &&
      outerRows k v u (r*u) m js && compareOuter k r m (v+1) tail

theorem compareOuter_sound {xs : List (ℕ × List ℕ)} (hc : compareOuter k r m u xs=true)
    (hl : u≤z) (hr : r*z≤y) (hm : y≤ m) (hy : 0<y) :
    mult k z≤ mult k y := by
  induction xs generalizing u with
  | nil =>
    have := of_decide_eq_true (show decide (m<r*u)=true from hc)
    have := Nat.mul_le_mul_left r hl
    omega
  | cons w tail ih =>
    obtain ⟨v,js⟩ := w
    simp only [compareOuter,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hu,hu',hu₀,hv,hv'⟩,hc₁⟩,hc⟩ := hc
    by_cases h : z≤v
    · have ht := outerRows_sound hc₁ hv hv' hu hu₀ ((Nat.mul_le_mul_left r hl).trans hr) hm
      have hs := (Nat.mul_le_mul_right (a y) (increasing.monotone (Nat.mul_le_mul_left k h))).trans
        (ht.trans (Nat.mul_le_mul_left _ (increasing.monotone hl)))
      rw [mult_eq k z,mult_eq k y,mul_right_comm (mult k y)] at hs
      exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hs (pos _ hy)) (pos _ (by omega))
    exact ih hc (by omega)


def squareOuter (i m : ℕ) : List ℕ → Bool
  | [] => decide (m< i)
  | j::tail => decide (0< i ∧ i≤j ∧ j≤2500000 ∧ 7*i≤5000000 ∧
      table5 j^2≤readTerm (7*i)) && squareOuter (j+1) m tail

theorem squareOuter_sound {xs : List ℕ} (hc : squareOuter i m xs=true) (hi : i≤y)
    (hm : y≤ m) : a y^2≤a (7*y) := by
  induction xs generalizing i with
  | nil => have := of_decide_eq_true (show decide (m< i)=true from hc);omega
  | cons j tail ih =>
    rw [squareOuter,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,hj,hj',hs,ht⟩,hc⟩ := hc
    by_cases h : y≤j
    · rw [table_eq j (by omega) hj'] at ht
      have hn : 0<a j^2 := pow_pos (pos _ (by omega)) _
      rw [readTerm_eq (by omega) hs (by omega)] at ht
      exact (Nat.pow_le_pow_left (increasing.monotone h) 2).trans
        (ht.trans (increasing.monotone (by omega)))
    exact ih hc (by omega)

end A211384Track20
#print axioms A211384Track20.outerRows_sound
#print axioms A211384Track20.compareOuter_sound
#print axioms A211384Track20.squareOuter_sound
