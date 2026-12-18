import A211384Track20WidthKeep
import A211384Aligned20Binary

/-!
# Lower bounds for an aligned width from local comparisons alone
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}

theorem aligned_end (h : Aligned n p q l V) (he : ¬Aligned.Cross l (l+1) (q-p))
    (hs : (2∣l ∧ s∣l+1) ∨ (2∣l+1 ∧ s∣l)) :
    mult 2 (s*(q-p))=mult 2 (q-p) := by
  rcases hs with ⟨hl,hf⟩|⟨hl,hf⟩
  · simpa using h.binary_left he (x:=1) (s:=s) (y:=1) (by simpa using hl) (by simpa using hf)
  simpa using h.binary_right he (x:=1) (s:=s) (y:=1) (by simpa using hl) (by simpa using hf)

theorem aligned_even_side (h : Aligned n p q l V) (he : ¬Aligned.Cross l (l+1) (q-p)) :
    ∃ y, p-1≤y ∧ y≤q-1 ∧ 3*(q-p)≤y ∧ mult 2 y=mult 2 (q-p) := by
  have h₀ := h.limits.2.1
  have h₁ := h.order
  by_cases hl : 2∣l
  · refine ⟨q-1,by omega,le_rfl,?_,?_⟩
    · rw [h.cofactor.2.1];exact Nat.mul_le_mul_right _ (by omega)
    rw [h.cofactor.2.1];exact aligned_end h he (.inl ⟨hl,dvd_refl _⟩)
  refine ⟨p-1,le_rfl,by omega,?_,?_⟩
  · rw [h.cofactor.1];exact Nat.mul_le_mul_right _ (by omega)
  rw [h.cofactor.1];exact aligned_end h he (.inr ⟨by omega,dvd_refl _⟩)

theorem aligned_local_gap (h : Aligned n p q l V) (he : ¬Aligned.Cross l (l+1) (q-p))
    (hq : q≤2500001) : 8645≤q-p := by
  obtain ⟨y,h₀,h₁,h₂,h₃⟩ := aligned_even_side h he
  have hp := h.limits.1
  have ht := h.grid_gap.1
  have hs : 357≤q-p := by
    by_contra! hh
    have hy : 12000≤y → 512≤ mult 2 y := fun h => by have := wide_seed h (by omega);omega
    have h₄ : 512≤ mult 2 y := by
      by_cases h : 12000≤y
      · exact hy h
      exact double_seed (by omega : 500≤y) (by omega : y≤250000)
    have h₅ : a (2*(q-p))≤511*a (q-p) := upperRows_sound
      (xs:=[25,64,112,154,210,253,280,314,339,349,356])
      (by decide +kernel) ht (by omega : q-p≤356)
    rw [mult_eq] at h₅
    have := Nat.le_of_mul_le_mul_right h₅ (pos _ (by omega))
    omega
  have h₄ : 12000≤y := by
    by_contra! hh
    have h₅ := Nat.mul_le_mul_left l hs
    rw [←h.cofactor.1] at h₅
    have h₆ := Nat.mul_le_mul (show l+1≤34 by omega) (show p≤12000 by omega)
    exact bounded _ (by rw [h.first];omega) h.bad
  have h₅ := wide_seed h₄ (by omega)
  by_contra! hh
  have h₆ : a (2*(q-p))≤(2^36-1)*a (q-p) := upperRows_sound
    (xs:=[428,1469,2954,5132,6149,7559,8139,8644])
    (by decide +kernel) ht (by omega : q-p≤8644)
  rw [mult_eq] at h₆
  have := Nat.le_of_mul_le_mul_right h₆ (pos _ (by omega))
  omega

end A211384Track20
#print axioms A211384Track20.aligned_end
#print axioms A211384Track20.aligned_even_side
#print axioms A211384Track20.aligned_local_gap
