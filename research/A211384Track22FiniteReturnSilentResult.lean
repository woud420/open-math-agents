import A211384Track22FiniteReturnSilentTwo

/-!
# Two distinct large omissions are necessary without an earlier parity loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_silent_many (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (ho : 2∣z)
    (hn : ¬4∣z) (hx : 9∣z ∨ 15∣z ∨ 21∣z) (hh : ¬OriginRise 2 q z 2) :
    ∃ r s, r∈z.primeFactors ∧ s∈z.primeFactors ∧ r≠s ∧ 181≤r ∧ 181≤s ∧
      2∣jointBlockCell 2 q z r s := by
  have ht : 3∣z := by omega
  have hu := odd_prime_not_even h.pair.right
    (by have := h.pair.right.large;have := h.pair.odd;omega)
  obtain ⟨r,s,hr,h₀,h₁,h₂,_,h₃,h₄,h₅⟩ := h.return_silent hz hs hf he hh
  exact ⟨r,s,hr,h₀,h₁,(return_silent_local hr h₂ h₃ ho).2.1 ht,
    return_silent_right_many h₀ h₄ ho ht hn hu hx,h₅⟩

theorem Peak.return_silent_result (h : Peak 2 q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hu : 2∣z ∨ z^161≤q^41)
    (hn : ¬4∣z) (hx : 9∣z ∨ 15∣z ∨ 21∣z)
    (ht : ∀ r s, r∈z.primeFactors → s∈z.primeFactors → 181≤r → 181≤s → r=s) :
    (FailedComposite 2 q z ∧ Earlier (2*q*z)) ∨ OriginRise 2 q z 2 := by
  by_cases hh : OriginRise 2 q z 2
  · exact .inr hh
  left
  apply h.test_descent (by omega) hc
  intro hf
  have ho := hu.elim id (fun hq=>(h.return_tie_band (by omega) (by omega) hs hf he hq).1)
  obtain ⟨r,s,hr,ht',hne,h₁,h₂,_⟩ := h.return_silent_many hz hs hf he ho hn hx hh
  exact hne (ht _ _ hr ht' h₁ h₂)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_silent_many
#print axioms A211384Rounding.Peak.return_silent_result
