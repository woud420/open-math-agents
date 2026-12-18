import A211384GreedyReader

/-!
# Odd steps through five million

It suffices to check growth between consecutive marks unless the
subinterval is a singleton with even upper endpoint.
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth
set_option maxHeartbeats 18000000
set_option maxRecDepth 48000
variable {b i e d : ℕ}

def OddBound (b e : ℕ) : Prop :=
  ∀ d : ℕ, b<d → d≤e → ¬2∣d → 2*a d≤3*a (d-1)

def oddSteps (b e : ℕ) : List ℕ → Bool
  | [] => b==e
  | i::xs => decide (0<b ∧ b< i ∧ i≤5000000 ∧
      ((i=b+1 ∧ 2∣i) ∨ (0<readTerm i ∧ 2*readTerm i≤3*readTerm b))) &&
      oddSteps i e xs

theorem odd_merge (h₀ : OddBound b i) (h₁ : OddBound i e) : OddBound b e := by
  intro d hl hu ho
  rcases le_or_gt d i with h|h
  · exact h₀ _ hl h ho
  exact h₁ _ h hu ho

theorem oddSteps_sound {xs : List ℕ} (h : oddSteps b e xs=true) : OddBound b e := by
  induction xs generalizing b with
  | nil =>
    simp only [oddSteps,beq_iff_eq] at h
    intro d hl hu
    omega
  | cons i xs ih =>
    rw [oddSteps,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hb,hi,hi',hv⟩,hc⟩ := h
    apply odd_merge _ (ih hc)
    intro d hl hu ho
    obtain ⟨hp,hq⟩ := hv.resolve_left (by omega)
    have hb' : readTerm b≠0 := by omega
    rw [readTerm_eq (by omega) hi' hp.ne',readTerm_eq hb (by omega) hb'] at hq
    exact (Nat.mul_le_mul_left 2 (increasing.monotone hu)).trans
      (hq.trans (Nat.mul_le_mul_left 3 (increasing.monotone (show b≤d-1 by omega))))

end A211384Track20
#print axioms A211384Track20.oddSteps_sound
