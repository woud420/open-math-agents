import A211384Track20FirstDilation

/-!
# Certifying comparisons of two quotient intervals from their endpoints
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
def lowerRows (k v u l m : ℕ) : List ℕ → Bool
  | [] => decide (m<l)
  | j::tail => decide (0<l ∧ l≤j ∧ j≤2500000 ∧ 0<k*l ∧ k*l≤2500000 ∧
      table5 (k*v)*table5 j≤table5 (k*l)*table5 u) &&
      lowerRows k v u (j+1) m tail

theorem lowerRows_sound {l : ℕ} {xs : List ℕ} (hc : lowerRows k v u l m xs=true)
    (hk : 0<k*v) (hv : k*v≤2500000) (hu : 0<u) (hh : u≤2500000)
    (hl : l≤y) (hm : y≤ m) :
    a (k*v)*a y≤a (k*y)*a u := by
  induction xs generalizing l with
  | nil => have := of_decide_eq_true (show decide (m<l)=true from hc);omega
  | cons j tail ih =>
    rw [lowerRows,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hp,hj,hj',hr,hs,ht⟩,hc⟩ := hc
    by_cases h : y≤j
    · rw [table_eq _ hk hv,table_eq j (by omega) hj',table_eq _ hr hs,
        table_eq _ hu hh] at ht
      exact (Nat.mul_le_mul_left _ (increasing.monotone h)).trans (ht.trans
        (Nat.mul_le_mul_right _ (increasing.monotone (Nat.mul_le_mul_left k hl))))
    exact ih hc (by omega)

def compareRows (k r m u : ℕ) : List (ℕ × List ℕ) → Bool
  | [] => decide (m<r*u)
  | (v,js)::tail => decide (0<u ∧ u≤v ∧ u≤2500000 ∧ 0<k*v ∧ k*v≤2500000) &&
      lowerRows k v u (r*u) m js && compareRows k r m (v+1) tail

theorem compareRows_sound {xs : List (ℕ × List ℕ)} (hc : compareRows k r m u xs=true)
    (hl : u≤z) (hr : r*z≤y) (hm : y≤ m) (hy : 0<y) :
    mult k z≤ mult k y := by
  induction xs generalizing u with
  | nil =>
    have := of_decide_eq_true (show decide (m<r*u)=true from hc)
    have := Nat.mul_le_mul_left r hl
    omega
  | cons w tail ih =>
    obtain ⟨v,js⟩ := w
    simp only [compareRows,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hu,hu',hu₀,hv,hv'⟩,hc₁⟩,hc⟩ := hc
    by_cases h : z≤v
    · have ht := lowerRows_sound hc₁ hv hv' hu hu₀ ((Nat.mul_le_mul_left r hl).trans hr) hm
      have hs := (Nat.mul_le_mul_right (a y) (increasing.monotone (Nat.mul_le_mul_left k h))).trans
        (ht.trans (Nat.mul_le_mul_left _ (increasing.monotone hl)))
      rw [mult_eq k z,mult_eq k y,mul_right_comm (mult k y)] at hs
      exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hs (pos _ hy)) (pos _ (by omega))
    exact ih hc (by omega)

end A211384Track20
#print axioms A211384Track20.lowerRows_sound
#print axioms A211384Track20.compareRows_sound
