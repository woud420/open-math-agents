import A211384Track22FiniteReturnGapDescent

/-!
# Growing slot and jump windows for a quotient supported on one prime after cancellation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.return_gap_window (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hp : ReturnRough p z 1)
    (ht : (residual (Q p z) b).primeFactors.card≤1)
    (hd : 12≤dilationDepth z) (hb : returnRange z (c*b)≤z)
    (h₀ : 0<b) (he : c*b≤a (z-1)) (h₁ : 4≤c)
    (hh : a (z-1)<c*(slots p q z+1) ∨
      (a z≤8*(a (z-1)+(c-2)) ∧ Q p z≠2*Q p (q*z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hv := h.return_gap hz hc (h.step_resets (by omega) (by omega) hs hf).2.1
    hp ht hd hb h₀ he (by omega)
  rcases hh with hh|⟨hh,hn⟩
  · have := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
    exact Nat.not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ this) hv) hh
  have hv' := Nat.mul_le_mul_left c (Nat.div_le_self (Q p z) (Nat.gcd (Q p z) (Q p (q*z))))
  have hx : 0<lossDiv p q z := loss_pos (by have := h.pair.left.large;omega) (by omega)
  have hg : c*lossDiv p q z≤a (z-1) := le_trans hv' hv
  have hm := h.return_margin hz hs hf hn (b:=c-1) (by
    rw [Nat.sub_mul,Nat.one_mul];omega) (by omega)
  have := step_base_size (by omega : 26≤z)
  omega

theorem Peak.return_gap_small (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hp : ReturnRough q z 1)
    (ht : (residual (Q q z) b).primeFactors.card≤1)
    (hd : 12≤dilationDepth z) (hb : returnRange z (2*b)≤z)
    (h₀ : 0<b) (he : 2*b≤a (z-1))
    (hi : p≤q) (hj : a (p*q)≤Q p z)
    (hh : modulus z≤8*a (z-1)) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨ha,_,hv⟩ := h.step_resets (by omega) (by omega) hs hf
  rw [←ha] at hh
  exact Nat.not_lt_of_ge hh (h.return_pair hz hs hf hi hj
    (h.symm.return_gap hz hc hv hp ht hd hb h₀ he (by decide)))

end A211384Rounding
#print axioms A211384Rounding.Peak.return_gap_window
#print axioms A211384Rounding.Peak.return_gap_small
