import A211384Track22FiniteCofaceForwardEight

/-!
# Eight distinct prime divisors at polynomial multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.forward_eight_descent (h : Peak p q z) (hz : 3001≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 11≤p) (hq : p≤q) (hm : 16*multiplier (p*q*z)^2*(forwardEnd p z-z)≤a (Nat.sqrt z))
    (hn : ¬ForwardEight z (forwardEnd p z) (multiplier (p*q*z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.test_descent (by omega) hc fun hf=>hn (h.forward_eight hz hs hf hh hp hq hm)

theorem forward_eight_polynomial (b k : Nat) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → ¬Nat.Prime z →
      (test p q z).oneSided (a (z-1)+2) → a (z-1)<2*(slots p q z+1) →
      11≤p → p≤q → multiplier (p*q*z)≤b*z^k →
      ¬ForwardEight z (forwardEnd p z) (multiplier (p*q*z)) → FailedComposite p q z ∧ Earlier (p*q*z) := by
  obtain ⟨w,hw⟩ := slot_root_power (b^2) (k*2+1)
  refine ⟨w+3001,?_⟩
  intro p q z h hz hc hs hh hp hq hm hn
  apply h.forward_eight_descent (by omega) hc hs hh hp hq _ hn
  have hv := hw _ z h.before (by omega)
    (Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega) (by omega)))
  have hu := Nat.pow_le_pow_left hm 2
  rw [Nat.mul_pow,←Nat.pow_mul] at hu
  have ht := (forward_end (by omega : 5≤p) h.base).2.2.2.1
  rw [Nat.pow_succ z,←Nat.mul_assoc (b^2),←Nat.mul_assoc 16 _ z] at hv
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hu) (by omega : forwardEnd p z-z≤z)) hv

end A211384Rounding
#print axioms A211384Rounding.Peak.forward_eight_descent
#print axioms A211384Rounding.forward_eight_polynomial
