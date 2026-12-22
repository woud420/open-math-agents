import A211384Track22ActualReachable

/-!
# Bounds on the cost of every factor from five through 256
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem edge_dilate (h₀ : edge (0+k) ≤ p*edge 0) (h₁ : edge (1+k) ≤ p*edge 1)
    (h₂ : edge (2+k) ≤ p*edge 2) (h₃ : edge (3+k) ≤ p*edge 3) :
    ∀ i, edge (i+k) ≤ p*edge i := by
  refine edge_four (P:=fun t => edge (t+k) ≤ p*edge t) h₀ h₁ h₂ h₃ ?_
  intro i hi
  rw [show i+4+k=i+k+4 by omega,edge_period,edge_period i,Nat.mul_left_comm p]
  exact Nat.mul_le_mul_left _ hi

theorem compare_box (hp : 0 < p) (h₀ : z ≤ p) (h₁ : p ≤ t)
    (hv : a t ≤ 8^k) (he : ∀ i, edge (i+(8+k)) ≤ z*edge i) (hq : 257 ≤ q) :
    a p ≤ 8^k ∧ rank q+(8+k) ≤ rank (p*q) :=
  ⟨(term_mono h₁).trans hv, rank_dilate hq
    (fun i => (he i).trans (Nat.mul_le_mul_right _ h₀)) hp⟩

theorem small_dilation_factor (hp : 5 ≤ p) (hu : p ≤ 256) (hq : 257 ≤ q) :
    ∃ k, 0 < k ∧ a p ≤ 8^k ∧ rank q+(8+k) ≤ rank (p*q) := by
  by_cases h₀ : p ≤ 5
  · refine ⟨1,by decide,compare_box (by omega) (by omega : 5 ≤ p) h₀ ?_
      (edge_dilate (by decide) (by decide) (by decide) (by decide)) hq⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  by_cases h₁ : p ≤ 15
  · refine ⟨2,by decide,compare_box (by omega) (by omega : 6 ≤ p) h₁ ?_
      (edge_dilate (by decide) (by decide) (by decide) (by decide)) hq⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  by_cases h₂ : p ≤ 32
  · refine ⟨3,by decide,compare_box (by omega) (by omega : 16 ≤ p) h₂ ?_
      (edge_dilate (by decide) (by decide) (by decide) (by decide)) hq⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  by_cases h₃ : p ≤ 64
  · refine ⟨5,by decide,compare_box (by omega) (by omega : 33 ≤ p) h₃ ?_
      (edge_dilate (by decide) (by decide) (by decide) (by decide)) hq⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  by_cases h₄ : p ≤ 128
  · refine ⟨6,by decide,compare_box (by omega) (by omega : 65 ≤ p) h₄ ?_
      (edge_dilate (by decide) (by decide) (by decide) (by decide)) hq⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel
  have h₅ := hu
  · refine ⟨8,by decide,compare_box (by omega) (by omega : 129 ≤ p) h₅ ?_
      (edge_dilate (by decide) (by decide) (by decide) (by decide)) hq⟩
    rw [←table_sound _ (by decide) (by decide)]
    decide +kernel

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.edge_dilate
#print axioms A211384Rounding.LastFall.compare_box
#print axioms A211384Rounding.LastFall.small_dilation_factor
