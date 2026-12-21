import A211384Track22FiniteReturnSilentOdd

/-!
# A parity descent test independent of the opposite prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_odd_descent (h : Peak 2 q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hu : 2∣z ∨ z^161≤q^41)
    (ht : (3∣z ∧ ∀ r∈z.primeFactors,r<181) ∨
          (¬5∣z ∧ ∀ r∈z.primeFactors,r<53) ∨
          (∀ r∈z.primeFactors, r<167 ∧ r≠5 ∧ r≠53 ∧ r≠61 ∧ r≠103))
    (hd : ¬ReturnOddLoss z) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  have ho := hu.elim id (fun hq=>(h.return_tie_band hz (by omega) hs hf he hq).1)
  exact hd (h.return_odd_loss hz (by omega) hs hf he ho ht)

theorem return_odd_preserved {z : Nat}
    (hp : ∀ r s i, r∈z.primeFactors → r≠2 → IsPrime s → 1< i → r*s*i∣2*z →
      2∣Q r i → ¬2∣Q r (s*i) → 2∣Q r (2*(z/r))) :
    ¬ReturnOddLoss z := by
  rintro ⟨r,s,i,hr,hne,hs,hi,hd,h₁,h₂,_,_,_,hf⟩
  exact hf (hp _ _ _ hr hne hs hi hd h₁ h₂)

end A211384Rounding
#print axioms A211384Rounding.Peak.return_odd_descent
#print axioms A211384Rounding.return_odd_preserved
