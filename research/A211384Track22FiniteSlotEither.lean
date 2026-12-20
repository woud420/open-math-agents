import A211384Track22FiniteSlotSix

/-!
# Removing the slot hypothesis from the two quotient estimates
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slot_either (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hm : 2*Q p (q*z)≤z) :
    multiplier (p*q*z)*Q p z^2*a (z-1)<2*Q p (q*z)^2*modulus z ∨ SlotSix z := by
  by_cases he : 2*(slots p q z+1)≤a (z-1)
  · have ht := h.origin_quadratic hz hs hf he
    rw [(h.step_resets (by omega) (by omega) hs hf).1] at ht
    exact .inl ht
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hi := Nat.le_of_dvd (q_pos (by omega : 0<p)
    (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))) (h.slot_divisor hz)
  exact .inr (h.slot_six hz hs hf (by omega) (by omega))

theorem Peak.slot_descent (h : Peak p q z) (hz : 26≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hm : 2*Q p (q*z)≤z) (ho : ¬SlotSix z)
    (hu : 2*Q p (q*z)^2*modulus z≤multiplier (p*q*z)*Q p z^2*a (z-1)) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent hz hc fun hf=>Nat.not_lt_of_ge hu ((h.slot_either hz hs hf hm).resolve_right ho)

theorem Peak.slot_cubic (h : Peak p q z) (hz : 26≤z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hf : (test p q z).fits (a (z-1)+2))
    (hk : 0<k) (hi : k*a z≤Q p (q*z)*a (z-1))
    (hl : 8*multiplier (p*q*z)*Q p (q*z)≤k*(a (z-1)-1)*a (z-1)) :
    k*multiplier (p*q*z)*Q p z^2<2*Q p (q*z)^3 := by
  apply h.origin_cubic hz hs hf _ hk hi
  exact Nat.le_of_not_lt fun hh=>Nat.not_lt_of_ge hl (h.slot_endpoint hz hs hf hh hk hi)

end A211384Rounding
#print axioms A211384Rounding.Peak.slot_either
#print axioms A211384Rounding.Peak.slot_descent
#print axioms A211384Rounding.Peak.slot_cubic
