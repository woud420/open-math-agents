import A211384Track22FiniteCofaceForwardModulus

/-!
# A second index with at least eight prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ForwardEight (z t m : Nat) :=
  ∃ d, z<d ∧ d≤t ∧ 8≤d.primeFactors.card ∧
    a (z-1)^4<16*m^2*(t-z)*modulus d

theorem Peak.forward_eight_at (h : Peak p q z) (hz : 3001≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (ht : z<t) (hu : 3*t≤4*(z-1)) (hv : FitsBelow p q z t)
    (hm : 16*multiplier (p*q*z)^2*(t-z)≤a (Nat.sqrt z)) :
    ForwardEight z t (multiplier (p*q*z)) := by
  have hy := step_base_size (by omega : 26≤z)
  have ha := Nat.sqrt_lt_self h.base
  have hj : 2*multiplier (p*q*z)≤slots p q z := by
    have hi := term_mono (by omega : Nat.sqrt z≤z-1)
    have hb := Nat.le_mul_of_pos_right (16*multiplier (p*q*z)^2) (by omega : 0<t-z)
    have hc := Nat.le_self_pow (by decide : (2:Nat)≠0) (multiplier (p*q*z))
    omega
  obtain ⟨d,hd,hd',he⟩ := h.forward_large (by omega) ht hv
  have hc := forward_fourth (by omega) hh (h.rung_product (by omega) hs hf hh hp).1 he hj
  have hq := h.pair.right.large
  have hn := Nat.mul_le_mul_right z (Nat.mul_le_mul hp hq)
  refine ⟨d,hd,hd',h.before.forward_eight (by omega : 3000≤z-1)
    (by omega) (by omega) (by omega) ?_,hc⟩
  exact lt_of_lt_of_le hc (Nat.mul_le_mul_right _ (le_trans hm
    (term_mono (Nat.sqrt_le_sqrt hd.le))))

theorem Peak.forward_eight (h : Peak p q z) (hz : 3001≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 11≤p) (hq : p≤q) (hm : 16*multiplier (p*q*z)^2*(forwardEnd p z-z)≤a (Nat.sqrt z)) :
    ForwardEight z (forwardEnd p z) (multiplier (p*q*z)) :=
  h.forward_eight_at hz hs hf hh (by omega) (forward_end (by omega) h.base).2.2.1
    (forward_narrow hp (by omega)) (h.forward_fits (by omega) hq) hm

end A211384Rounding
#print axioms A211384Rounding.Peak.forward_eight_at
#print axioms A211384Rounding.Peak.forward_eight
