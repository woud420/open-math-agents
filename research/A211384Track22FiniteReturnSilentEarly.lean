import A211384Track22FiniteReturnSilentResult

/-!
# A small-prime support forces an earlier loss of parity or descent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_silent_small (h : Peak 2 q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hu : 2∣z ∨ z^161≤q^41)
    (ht : (3∣z ∧ ∀ r∈z.primeFactors,r<181) ∨
          (¬5∣z ∧ ∀ r∈z.primeFactors,r<53) ∨
          (∀ r∈z.primeFactors, r<167 ∧ r≠5 ∧ r≠53 ∧ r≠61 ∧ r≠103)) :
    (FailedComposite 2 q z ∧ Earlier (2*q*z)) ∨ OriginRise 2 q z 2 := by
  by_cases hh : OriginRise 2 q z 2
  · exact .inr hh
  left
  apply h.test_descent (by omega) hc
  intro hf
  have ho := hu.elim id (fun hq=>(h.return_tie_band (by omega) (by omega) hs hf he hq).1)
  obtain ⟨r,_,hr,_,_,h₂,_,h₃,_⟩ := h.return_silent hz hs hf he hh
  have hv := return_silent_local hr h₂ h₃ ho
  rcases ht with ⟨h₁,h₄⟩|⟨h₁,h₄⟩|ht
  · exact Nat.not_le_of_lt (h₄ _ hr) (hv.2.1 h₁)
  · have h₅ := h₄ _ hr
    have h₆ := (Nat.mem_primeFactors.mp hr).2.1
    rw [show r=5 by omega] at h₆
    exact h₁ h₆
  have := ht _ hr
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.return_silent_small
