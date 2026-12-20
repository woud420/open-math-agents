import A211384Track22FiniteCofaceForwardLarge

/-!
# Five distinct odd primes strictly after the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ForwardFive (z t : Nat) :=
  ∃ d, z<d ∧ d≤t ∧ FiveOdd d ∧ a (z-1)^3<8*d*modulus d

theorem Peak.forward_five_at (h : Peak p q z) (hz : 3001≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hp : 3≤p) (ht : z<t) (hu : t≤2*(z-1)) (hv : FitsBelow p q z t)
    (hm : 2*multiplier (p*q*z)^2≤a (z-1)) :
    ForwardFive z t := by
  have hy := step_base_size (by omega : 26≤z)
  have hj : 2*multiplier (p*q*z)≤slots p q z := by
    by_cases hm' : multiplier (p*q*z)≤2
    · omega
    have := Nat.mul_le_mul_left (multiplier (p*q*z)) (by omega : 3≤multiplier (p*q*z))
    rw [Nat.pow_two] at hm
    rw [Nat.mul_comm _ 3] at this
    omega
  obtain ⟨d,hd,hd',he⟩ := h.forward_large (by omega) ht hv
  have hc := forward_spike (d:=d) (by omega) hh
    (h.rung_product (by omega) hs hf hh hp).1 he hj
    (by rw [Nat.mul_comm d];exact Nat.mul_le_mul hm (by omega))
  have hq := h.pair.right.large
  have hn := Nat.mul_le_mul_right z (Nat.mul_le_mul hp hq)
  refine ⟨d,hd,hd',h.before.half_five_odd (by omega : 3000≤z-1)
    (by omega) (by omega) (by omega) hc,hc⟩

theorem forward_short (hp : 5≤p) (hz : 6≤z) : forwardEnd p z≤2*(z-1) := by
  have he := (forward_end hp (by omega : 1<z)).2.1
  by_contra! hv
  have hi := Nat.mul_le_mul_left (p-2) hv
  have ha : p*z=(p-2)*z+2*z := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have hx := Nat.mul_le_mul_right (z-2) (by omega : 3≤p-2)
  rw [Nat.mul_succ,show 2*(z-1)=z+(z-2) by omega,Nat.mul_add] at hi
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.forward_five_at
#print axioms A211384Rounding.forward_short
