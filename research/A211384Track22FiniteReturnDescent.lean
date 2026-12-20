import A211384Track22FiniteReturnSource
import A211384Track22FiniteReturnFace

/-!
# Descent at small jumps without the large-slot or four-prime hypotheses
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnSource (p z b d : Nat) :=
  ∃ r∈z.primeFactors,r≠p ∧ r≤p^rootIndex p z ∧
    r^b<spanRisePart p z r ∧ z<spanRisePart p z r^(2*d)

theorem return_source_uniform (b d : Nat) (hd : d=25344) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → w≤z → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a z≤8*a (z-1) → a (p*q)≤Q p z → ReturnSource q z b d := by
  obtain ⟨w,hw⟩ := return_joint_uniform b 2 d hd
  refine ⟨w+27,?_⟩
  intro p q z h hp hz hc hs hf hj hu
  have hl := h.pair.left.large
  have hr := h.pair.right.large
  have ho := h.pair.odd
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  have hx := (h.step_resets (by omega) (by omega) hs hf).2.2
  exact hw _ q z h.before (by omega) hv hc h.pair.right (by omega) hx
    (Nat.lt_of_not_ge fun he=>Nat.not_lt_of_ge hj (h.return_pair (by omega) hs hf hp hu he))

theorem return_descent_uniform (b d : Nat) (hd : d=25344) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → w≤z → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → modulus z≤8*a (z-1) →
      a (p*q)≤Q p z → ¬ReturnSource q z b d →
      FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := return_source_uniform b d hd
  refine ⟨w+27,?_⟩
  intro p q z h hp hz hc hs hj hu he
  apply h.test_descent (by omega) hc
  intro hf
  exact he (hw _ _ _ h hp (by omega) hc hs hf
    (by rw [(h.step_resets (by omega) (by omega) hs hf).1];exact hj) hu)

theorem return_bounded_descent (b c d : Nat) (hd : d=25344) :
    ∃ w, ∀ p q z, Peak p q z → p≤q → q≤c → w≤z → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → modulus z≤8*a (z-1) →
      ¬ReturnSource q z b d → FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := return_descent_uniform b d hd
  obtain ⟨v,hv⟩ := uniform_quotients (a (c*c))
  refine ⟨v+w+27,?_⟩
  intro p q z h hp hq hz hc hs hj he
  have ht := h.pair.left.large
  have hu := h.pair.right.large
  have hi := Nat.mul_le_mul_right z (Nat.mul_le_mul ht hu)
  have hk := hv _ _ _ h.before ht (by omega : v≤z) (by omega)
  exact hw _ _ _ h hp (by omega) hc hs hj
    (Nat.le_trans (term_mono (Nat.mul_le_mul (by omega : p≤c) hq)) hk.le) he

end A211384Rounding
#print axioms A211384Rounding.return_source_uniform
#print axioms A211384Rounding.return_descent_uniform
#print axioms A211384Rounding.return_bounded_descent
