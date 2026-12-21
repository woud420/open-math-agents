import A211384Track22FiniteReturnSilentDouble

/-!
# Additional even shapes requiring a pair of large primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnEvenShape (z : Nat) : Prop :=
  3∣z ∧ ¬256∣z ∧
  ((¬4∣z ∧ (9∣z ∨ 15∣z ∨ 21∣z)) ∨
    (4∣z ∧ (8∣z → ¬16∣z → 9∣z ∨ 21∣z)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
theorem return_silent_extra (hr : r∈z.primeFactors) (hh : JointSilent 2 (q*z) r)
    (ho : 2∣z) (hu : ¬2∣q) (hx : ReturnEvenShape z) :
    181≤r := by
  rcases hx with ⟨ht,hn,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩
  · exact return_silent_right_many hr hh ho ht h₁ hu h₂
  by_cases h₅ : 8∣z ∧ ¬16∣z
  · rcases h₂ h₅.1 h₅.2 with h|h
    · exact return_silent_shifted hr hh h₁ ht hu (by decide : 1<36) (by omega)
        (by omega) (by decide +kernel)
    exact return_silent_shifted hr hh h₁ ht hu (by decide : 1<84) (by omega)
      (by omega) (by decide +kernel)
  exact return_silent_four hr hh h₁ ht hu (by omega)


theorem Peak.return_silent_many_extra (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (ho : 2∣z)
    (hx : ReturnEvenShape z) (hh : ¬OriginRise 2 q z 2) :
    ∃ r s, r∈z.primeFactors ∧ s∈z.primeFactors ∧ r≠s ∧ 181≤r ∧ 181≤s ∧
      2∣jointBlockCell 2 q z r s := by
  have ht := hx.1
  have hu := odd_prime_not_even h.pair.right
    (by have := h.pair.right.large;have := h.pair.odd;omega)
  obtain ⟨r,s,hr,h₀,h₁,h₂,_,h₃,h₄,h₅⟩ := h.return_silent hz hs hf he hh
  exact ⟨r,s,hr,h₀,h₁,(return_silent_local hr h₂ h₃ ho).2.1 ht,
    return_silent_extra h₀ h₄ ho hu hx,h₅⟩

theorem Peak.return_silent_result_extra (h : Peak 2 q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hu : 2∣z ∨ z^161≤q^41)
    (hx : ReturnEvenShape z)
    (ht : ∀ r s, r∈z.primeFactors → s∈z.primeFactors → 181≤r → 181≤s → r=s) :
    (FailedComposite 2 q z ∧ Earlier (2*q*z)) ∨ OriginRise 2 q z 2 := by
  by_cases hh : OriginRise 2 q z 2
  · exact .inr hh
  left
  apply h.test_descent (by omega) hc
  intro hf
  have ho := hu.elim id (fun hq=>(h.return_tie_band (by omega) (by omega) hs hf he hq).1)
  obtain ⟨r,s,hr,ht',hne,h₁,h₂,_⟩ := h.return_silent_many_extra hz hs hf he ho hx hh
  exact hne (ht _ _ hr ht' h₁ h₂)

end A211384Rounding
#print axioms A211384Rounding.return_silent_extra
#print axioms A211384Rounding.Peak.return_silent_many_extra
#print axioms A211384Rounding.Peak.return_silent_result_extra
