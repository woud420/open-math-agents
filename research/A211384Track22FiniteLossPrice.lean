import A211384Track22StepLossPrice
import A211384Track22FiniteEndpointPair

/-!
# A failed rounding test from the size of the quotient drop
-/
namespace A211384Rounding

variable {p q z b c : Nat}

theorem Peak.earlier_loss (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hl : 2*Q p (q*z)<Q p z)
    (hx : Q p (q*z)*a z≤4*(Q p z-Q p (q*z))*(a (z-1)+2)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  have hf : ¬(test p q z).fits (proposal a z 1 z) := by
    rw [show proposal a z 1 z=a (z-1)+2 by unfold proposal next;omega]
    exact fun he=>Nat.not_le_of_lt (h.loss_price hz hs he hl) hx
  exact ⟨⟨z,1,hz,Nat.le_refl _,hc,one_dvd _,hf⟩,
    composite_from_failure h hz (Nat.le_refl _) hc (one_dvd _) hf⟩

theorem earlier_bounded_loss (b c : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤p*q*z → 26≤z → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → Q p (q*z)≤b → a z≤c*(a (z-1)+2) →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := uniform_peak_quotients (2*b+b*c)
  refine ⟨w,?_⟩
  intro p q z h hn hz hc hs hb hx
  have ht := hw p q z h hn p h.pair.left.large
  refine h.earlier_loss hz hc hs (by omega) ?_
  apply Nat.le_trans (Nat.mul_le_mul hb hx)
  rw [←Nat.mul_assoc b]
  exact Nat.mul_le_mul_right _ (by omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.earlier_loss
#print axioms A211384Rounding.earlier_bounded_loss
