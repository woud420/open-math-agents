import A211384Track22FiniteCornerLossWitness
import A211384Track22FiniteInterp

/-!
# Third-deletion tests for an earlier composite
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.third_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hn : ¬ThirdWitness p q z (multiplier (p*q*z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc (fun hf=>hn (h.third_required hz hs hf))

theorem Peak.third_odd_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hx : a z≤8*(a (z-1)-1)) (hb : 0<b) (ho : ¬2∣b) (hsz : 3*b≤a (z-1)-1)
    (hn : ¬ThirdWitness p q z (b*multiplier (p*q*z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc (fun hf=>hn (h.third_odd hz hs hf hx hb ho hsz))

theorem Peak.third_early_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hb : 0<b) (hh : b≤multiplier (p*q*z)) (hn : ¬ThirdWitness p q z b) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨he,ha,hb'⟩ := h.step_resets (by omega) (by omega) hs hf
  apply hn
  rw [←prime_cut_witness h.pair.left h.pair.right h.base he ha hb' hb]
  intro hd
  have ht := need_bigger (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large) (Nat.zero_lt_of_lt h.base) h.loss
  exact Nat.not_le_of_gt ht (Nat.le_trans (Nat.le_of_dvd hb hd) hh)

end A211384Rounding
#print axioms A211384Rounding.Peak.third_descent
#print axioms A211384Rounding.Peak.third_odd_descent
#print axioms A211384Rounding.Peak.third_early_descent
