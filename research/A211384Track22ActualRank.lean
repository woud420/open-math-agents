import A211384Track22ActualTest
import Mathlib.Data.Nat.Find

/-!
# Four integer endpoints per doubling interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

/-- Starting at 9, 11, 13, 16, repeat at twice the scale. -/
def edge : ℕ → ℕ
  | 0 => 9
  | 1 => 11
  | 2 => 13
  | 3 => 16
  | k+4 => 2*edge k

theorem edge_up (k : ℕ) : edge k < edge (k+1) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 | 3 => decide
    | k+4 =>
      rw [show k+4+1=k+1+4 by omega,edge,edge]
      exact Nat.mul_lt_mul_of_pos_left (ih k (by omega)) (by decide)

theorem edge_bound (k : ℕ) : k ≤ edge k := by
  induction k with
  | zero => omega
  | succ k ih => exact ih.trans_lt (edge_up k)

theorem edge_mono (hk : k ≤ l) : edge k ≤ edge l := by
  induction l with
  | zero => rw [show k=0 by omega]
  | succ l ih =>
    by_cases he : k=l+1
    · rw [he]
    exact (ih (by omega)).trans (edge_up l).le

def rank (t : ℕ) := Nat.find (show ∃ k, t ≤ edge k from ⟨t,edge_bound t⟩)
def mass (t : ℕ) := 2^35 * a t

theorem rank_cover (t : ℕ) : t ≤ edge (rank t) :=
  Nat.find_spec (show ∃ k, t ≤ edge k from ⟨t,edge_bound t⟩)

theorem rank_le (ht : t ≤ edge k) : rank t ≤ k :=
  Nat.find_min' (show ∃ k, t ≤ edge k from ⟨t,edge_bound t⟩) ht

theorem rank_ge (ht : edge k < t) : k < rank t :=
  lt_of_not_ge fun h => ht.not_ge ((rank_cover t).trans (edge_mono h))

theorem rank_strict (hk : k < rank t) : edge k < t :=
  lt_of_not_ge fun ht => hk.not_ge (rank_le ht)

theorem rank_mono (ht : t ≤ r) : rank t ≤ rank r :=
  rank_le (ht.trans (rank_cover r))

theorem rank_start (ht : 257 ≤ t) : 20 ≤ rank t := rank_ge (k:=19) ht

theorem rank_double (t : ℕ) : rank (2*t) ≤ rank t+4 := by
  apply rank_le
  rw [edge]
  exact Nat.mul_le_mul_left _ (rank_cover _)

theorem rank_half (ht : 257 ≤ r) (hx : 2*x ≤ r+1) : rank x+4 ≤ rank r := by
  have hh := rank_start ht
  have hr := rank_cover r
  rw [←Nat.sub_add_cancel (show 4 ≤ rank r by omega),edge] at hr
  have := rank_le (show x ≤ edge (rank r-4) by omega)
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.edge_up
#print axioms A211384Rounding.LastFall.rank_cover
#print axioms A211384Rounding.LastFall.rank_ge
#print axioms A211384Rounding.LastFall.rank_double
#print axioms A211384Rounding.LastFall.rank_half
