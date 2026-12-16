import A211384SuperTripleBoundary
import A211384SuperTripleSixth

/-!
# Large losses immediately before a sixfold prime
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Boundary

/-- If neither of the two loss tests persists to r-1, only seven positions remain. -/
theorem six (B : ℕ) (hc : 8≤C) :
    ∀ᶠ r : ℕ in atTop, r.Prime → Q 2 (6*r)=2 → 2 < Q 2 (6*r-1) →
      (Loss 3 3 B r ∧ (Loss 3 3 B (r-1) ∨
        Reset C (3*r-1) ∨ Reset C (3*r-2))) ∨
      (Loss 2 5 B r ∧ (∀ s, 2*r≤5*s → 25*s<12*r → Loss 5 5 B s) ∧
        (Loss 2 5 B (r-1) ∨ Reset C (2*r-1) ∨ Reset C (5*r-1) ∨
          Reset C (5*r-2) ∨ Reset C (5*r-3) ∨ Reset C (5*r-4))) := by
  let H := B*(C^5)^2
  have h₁ : B≤H := Nat.le_mul_of_pos_right B (Nat.pow_pos (Nat.pow_pos (by omega)))
  have h₂ : 1+a 2 ≤ C := (show 1+a 2≤8 by decide).trans hc
  have h₃ : 1+a 3 ≤ C := (show 1+a 3≤8 by decide).trans hc
  have h₅ : 1+a 5 ≤ C := (show 1+a 5≤8 by decide).trans hc
  filter_upwards [six_interval_drop H,eventually_ge_atTop 3] with r h hr hr' hv hw
  rcases h hr' hv hw with h|⟨h,hs⟩
  · refine .inl ⟨loss_mono h₁ h,or_iff_not_imp_left.mpr fun ha => ?_⟩
    have h₄ : B*(C^(max 3 3*1))^2 ≤ H :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (by decide)) _)
    obtain ⟨i,hi,hl⟩ := inside (by omega : 2≤C) Nat.prime_three Nat.prime_three hr' hr h₃ h₃
      (by omega : 0<r-1) (by omega) (by omega : r≤r-1+1) (loss_mono h₄ h) ha
    rcases (show i=3*r-1 ∨ i=3*r-2 by omega) with rfl|rfl
    · exact .inl hi
    exact .inr hi
  refine .inr ⟨loss_mono h₁ h,fun s hl hu => loss_mono h₁ (hs s hl hu),
    or_iff_not_imp_left.mpr fun ha => ?_⟩
  obtain ⟨i,hi,hl⟩ := inside (by omega : 2≤C) Nat.prime_two (by decide : Nat.Prime 5) hr' hr h₂ h₅
    (by omega : 0<r-1) (by omega) (by omega : r≤r-1+1) h ha
  rcases (show i=2*r-1 ∨ i=5*r-1 ∨ i=5*r-2 ∨ i=5*r-3 ∨ i=5*r-4 by omega)
    with rfl|rfl|rfl|rfl|rfl
  · exact .inl hi
  · exact .inr (.inl hi)
  · exact .inr (.inr (.inl hi))
  · exact .inr (.inr (.inr (.inl hi)))
  exact .inr (.inr (.inr (.inr hi)))

end Boundary

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Boundary.six
