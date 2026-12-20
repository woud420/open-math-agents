import A211384Track22FiniteCofaceForwardFive
import A211384Track22FiniteSlotPower

/-!
# Descent from the absence of a second five-prime index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.forward_five (h : Peak p q z) (hz : 3001≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 5≤p) (hq : p≤q) (hm : 2*multiplier (p*q*z)^2≤a (z-1)) :
    ForwardFive z (forwardEnd p z) :=
  h.forward_five_at hz hs hf hh (by omega) (forward_end hp h.base).2.2.1
    (forward_short hp (by omega)) (h.forward_fits hp hq) hm

theorem Peak.forward_five_descent (h : Peak p q z) (hz : 3001≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 5≤p) (hq : p≤q) (hm : 2*multiplier (p*q*z)^2≤a (z-1))
    (hn : ¬ForwardFive z (forwardEnd p z)) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>hn (h.forward_five hz hs hf hh hp hq hm)

theorem forward_polynomial (b k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p q z+1) →
      5≤p → p≤q → multiplier (p*q*z)≤b*z^k →
      ¬ForwardFive z (forwardEnd p z) → FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := slot_root_power (b^2) (k*2)
  refine ⟨w+3001,?_⟩
  intro p q z h hz hc hs hh hp hq hm hn
  apply h.forward_five_descent (by omega) hc hs hh hp hq _ hn
  have hv := hw _ z h.before (by omega)
    (Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega) (by omega)))
  have hu := Nat.pow_le_pow_left hm 2
  rw [Nat.mul_pow,←Nat.pow_mul] at hu
  have hx := Nat.sqrt_lt_self h.base
  exact le_trans (by omega : _≤a (Nat.sqrt z)) (term_mono (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.forward_five
#print axioms A211384Rounding.Peak.forward_five_descent
#print axioms A211384Rounding.forward_polynomial
