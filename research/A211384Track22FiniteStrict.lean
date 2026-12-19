import A211384Track22StepTest
import A211384Track22FiniteStep

/-!
# A criterion for any earlier composite to fail the original rounding test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def FailedComposite (p q z : Nat) :=
  ∃ i d, 26 ≤ i ∧ i ≤ z ∧ ¬Nat.Prime i ∧ d ∣ a i ∧
    ¬(test p q z).fits (proposal a i d z)

theorem Peak.step_equiv (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) :
    FailedComposite p q z ↔ ¬JumpThree p q z := by
  constructor
  · rintro ⟨i,d,hi,hl,_,hd,hf⟩
    exact (h.step_proposals (by omega) hs).mp ⟨i,d,by omega,hl,hd,hf⟩
  exact fun hh => ⟨z,1,hz,Nat.le_refl _,hc,one_dvd _,(h.step_test (by omega) hs hh).1 1 (by decide)⟩

theorem Peak.step_earlier (h : Peak p q z) (hi : 26 ≤ i) (hl : i ≤ z)
    (hc : ¬Nat.Prime i) (hd : d ∣ a i) (hs : (test p q z).oneSided (proposal a i d z))
    (ht : ¬JumpThree p q z) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  have hf : ¬(test p q z).fits (proposal a i d z) :=
    fun he => ht (h.step_required (by omega) proposal_pos hs he)
  exact ⟨⟨i,d,hi,hl,hc,hd,hf⟩,composite_from_failure h hi hl hc hd hf⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.step_equiv
#print axioms A211384Rounding.Peak.step_earlier
