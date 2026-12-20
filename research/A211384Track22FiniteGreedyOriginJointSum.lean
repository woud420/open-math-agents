import A211384Track22FiniteGreedyOriginSpill

/-!
# A bilateral bound that pays a nonlinear charge once per earlier pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset (Nat × Nat)} {f : Nat × Nat → Nat}

def originPairSum (l : Finset (Nat × Nat)) (f : Nat × Nat → Nat) (k : Nat) :=
  ∏ w∈l.filter (fun w=>w.1+w.2≤k), f w

theorem origin_pair_sum_dvd (hk : k≤m) (l : Finset (Nat × Nat)) (f : Nat × Nat → Nat) :
    originPairSum l f k∣originPairSum l f m := by
  apply Finset.prod_dvd_prod_of_subset
  intro w hw
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
    le_trans (Finset.mem_filter.mp hw).2 hk⟩

theorem origin_pair_sum_add (hi : 0< i) (hj : 0<j) (hl : (i,j)∈l)
    (f : Nat × Nat → Nat) :
    f (i,j)*originPairSum l f (i+j-1)∣originPairSum l f (i+j) := by
  have hu : (i,j)∉l.filter (fun w=>w.1+w.2≤ i+j-1) := by
    intro hh
    have hv : i+j≤ i+j-1 := (Finset.mem_filter.mp hh).2
    omega
  rw [originPairSum,←Finset.prod_insert hu]
  apply Finset.prod_dvd_prod_of_subset
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl|hw
  · exact Finset.mem_filter.mpr ⟨hl,Nat.le_refl _⟩
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
    le_trans (Finset.mem_filter.mp hw).2 (Nat.sub_le _ _)⟩

def OriginPaid (p q z d b : Nat) (l : Finset (Nat × Nat)) (f : Nat × Nat → Nat) :=
  ∀ i j, CornerIndex z i → CornerIndex z j →
    originJoint p q z d i j∣b*(if (i,j)∈l then f (i,j) else 1)

theorem OriginPaid.row (h : OriginPaid p q z d b l f) (hi : CornerIndex z i)
    (hj : CornerIndex z j) :
    originJoint p q z d i j*originPairSum l f (i+j-1)∣b*originPairSum l f (i+j) := by
  apply Nat.dvd_trans (Nat.mul_dvd_mul_right (h i j hi hj) _)
  rw [Nat.mul_assoc]
  apply Nat.mul_dvd_mul_left
  split
  · exact origin_pair_sum_add hi.1 hj.1 (by assumption) _
  rw [Nat.one_mul]
  exact origin_pair_sum_dvd (Nat.sub_le _ _) _ _

end A211384Rounding
#print axioms A211384Rounding.origin_pair_sum_add
#print axioms A211384Rounding.OriginPaid.row
