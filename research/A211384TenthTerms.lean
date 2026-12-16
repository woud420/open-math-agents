import A211384ShortWeigh

/-!
# Combining Chebyshev weights at selected denominators
-/
noncomputable section
namespace A211384Tenth
open A211384Short
open Finset Real Chebyshev A211384Cheb
open ArithmeticFunction hiding log
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def valid (A : ℕ) : Rows → Bool
  | [] => true
  | (d,_)::L => decide (d∣A ∧ (9∣d ∨ 10∣d)) && valid A L

theorem dots_same {A n m : ℕ} {L : Rows} (h : valid A L)
    (h₁ : n/9=m/9) (h₂ : n/10=m/10) : dots n L=dots m L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨d,c⟩ := x
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    have hs : n/d=m/d := by
      rcases h.1.2 with ⟨r,rfl⟩|⟨r,rfl⟩ <;>
        rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] <;> first | rw [h₁] | rw [h₂]
    rw [dots,dots,hs,ih h.2]

end A211384Tenth
#print axioms A211384Tenth.dots_same
