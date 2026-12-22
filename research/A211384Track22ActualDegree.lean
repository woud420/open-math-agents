import A211384Track22ActualRank

/-!
# Products and prime multiples in the index scale
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem edge_period (n : ℕ) : edge (n+4) = 2 * edge n := by rw [edge]

theorem edge_four {P : ℕ → Prop} (a₀ : P 0) (a₁ : P 1) (a₂ : P 2) (a₃ : P 3)
    (hs : ∀ i, P i → P (i+4)) (k : ℕ) : P k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact a₀
    | 1 => exact a₁
    | 2 => exact a₂
    | 3 => exact a₃
    | k+4 => exact hs _ (ih k (by omega))

theorem edge_multiply (k l : ℕ) : edge (k+l+12) ≤ edge k * edge l := by
  have aux (k : ℕ) (h₀ : edge (k+0+12) ≤ edge k*edge 0)
      (h₁ : edge (k+1+12) ≤ edge k*edge 1) (h₂ : edge (k+2+12) ≤ edge k*edge 2)
      (h₃ : edge (k+3+12) ≤ edge k*edge 3) :
      edge (k+l+12) ≤ edge k * edge l := by
    refine edge_four (P:=fun t => edge (k+t+12) ≤ edge k*edge t) h₀ h₁ h₂ h₃ ?_ l
    intro t ht
    rw [show k+(t+4)+12=k+t+12+4 by omega,edge_period,edge_period t,
      Nat.mul_left_comm (edge k)]
    exact Nat.mul_le_mul_left _ ht
  refine edge_four (P:=fun t => edge (t+l+12) ≤ edge t * edge l)
    (aux 0 ?_ ?_ ?_ ?_) (aux 1 ?_ ?_ ?_ ?_) (aux 2 ?_ ?_ ?_ ?_) (aux 3 ?_ ?_ ?_ ?_) ?_ k
  all_goals first | decide | skip
  intro t ht
  rw [show t+4+l+12=t+l+12+4 by omega,edge_period,edge_period t,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ht

theorem rank_product (hx : 257 ≤ x) (hy : 257 ≤ y) :
    rank x + rank y + 11 ≤ rank (x*y) := by
  have h₁ := rank_start hx
  have h₂ := rank_start hy
  have hh := edge_multiply (rank x-1) (rank y-1)
  have ha := rank_strict (show rank x-1 < rank x by omega)
  have hb := rank_strict (show rank y-1 < rank y by omega)
  have ht := rank_ge (hh.trans_lt ((Nat.mul_le_mul_right _ ha.le).trans_lt
    (Nat.mul_lt_mul_of_pos_left hb (show 0 < x by omega))))
  omega

theorem rank_dilate (hx : 257 ≤ x)
    (hh : ∀ j, edge (j+k) ≤ p*edge j) (hp : 0 < p) :
    rank x + k ≤ rank (p*x) := by
  have h₁ := rank_start hx
  have ht := rank_ge ((hh (rank x-1)).trans_lt (Nat.mul_lt_mul_of_pos_left
    (rank_strict (show rank x-1 < rank x by omega)) hp))
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.edge_multiply
#print axioms A211384Rounding.LastFall.rank_product
#print axioms A211384Rounding.LastFall.rank_dilate
