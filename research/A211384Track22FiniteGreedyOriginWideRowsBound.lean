import A211384Track22FiniteGreedyOriginWideRowsApart

/-!
# Bounding the cost of excluding small multiplier indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {T : Finset Nat}

def OriginRowClear (z : Nat) (T : Finset Nat) (i : Nat) :=
  ∀ u∈T,u∣i → u<z

def originRowTrim (z : Nat) (T : Finset Nat) := T.filter (fun u=>0<u ∧ u<z)

def originRowCost (n z b : Nat) (T : Finset Nat) :=
  (∏ u∈originRowTrim z T,a u)*Nat.lcmUpto b^(n.log2+1)

theorem origin_row_trim_pos (z : Nat) (T : Finset Nat) :
    0<∏ u∈originRowTrim z T,a u :=
  Finset.prod_pos fun _ hu=>positive (Finset.mem_filter.mp hu).2.1

theorem origin_row_cost_bound (hz : 1<z) (n b : Nat) (T : Finset Nat) :
    originRowCost n z b T≤a (z-1)^T.card*Nat.lcmUpto b^(n.log2+1) := by
  apply Nat.mul_le_mul_right
  apply le_trans (Finset.prod_le_pow_card _ _ (a (z-1)) fun _ hu=>term_mono
    (Nat.le_sub_one_of_lt (Finset.mem_filter.mp hu).2.2))
  exact Nat.pow_le_pow_right (positive (by omega)) (Finset.card_filter_le ..)

theorem origin_row_clear_bits (hl : OriginRowClear z T i)
    (u : Nat) (hu : 0<u) (hd : u∣i) (he : u∣j ∨ u∈T) :
    a u∣a (Nat.gcd i j)*(∏ u∈originRowTrim z T,a u) := by
  rcases he with he|he
  · exact Nat.dvd_mul_right_of_dvd (divides (Nat.dvd_gcd hd he)) _
  have hv : u∈originRowTrim z T := Finset.mem_filter.mpr ⟨he,hu,hl u he hd⟩
  exact Nat.dvd_mul_left_of_dvd (Finset.dvd_prod_of_mem _ hv) _

theorem origin_row_clear_bound (hi : 0< i) (hj : 0<j) (hl : i≤n) (hm : j≤n)
    (hf : OriginRowClear z T i) (hg : OriginRowClear z T j)
    (ha : ¬OriginRowApart b T i j) :
    Nat.gcd (a i) (a j)≤a (Nat.gcd i j)*originRowCost n z b T := by
  have h₁ := positive (Nat.gcd_pos_of_pos_left j hi)
  have h₂ := origin_row_trim_pos z T
  apply Nat.le_of_dvd (Nat.mul_pos h₁ (Nat.mul_pos h₂ (Nat.pow_pos (Nat.lcmUpto_pos b))))
  rw [←Nat.mul_assoc]
  apply origin_row_cover hi hj hl hm (Nat.mul_pos h₁ h₂) (origin_row_clear_bits hf) _ ha
  rw [Nat.gcd_comm i j]
  exact origin_row_clear_bits hg

end A211384Rounding
#print axioms A211384Rounding.origin_row_cost_bound
#print axioms A211384Rounding.origin_row_clear_bound
