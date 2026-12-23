import A211384Track22RecoverPulseFace

/-!
# Shortening the power by four levels in the multiplier bound
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem power_half_depth (hi : 1 < i) (ht : 4*i ≤ 2*(t+2)) :
    (i/2)^(2*(t+2)) ≤ i^(2*t) := by
  have ha : i^4 ≤ 2^(2*(t+2)) := by
    refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
    rw [←Nat.pow_mul,Nat.mul_comm i 4]
    exact Nat.pow_le_pow_right (by decide) ht
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < i) (n:=4))
  refine (Nat.mul_le_mul_right _ ha).trans ?_
  rw [←Nat.mul_pow,←Nat.pow_add,show 4+2*t=2*(t+2) by omega]
  exact Nat.pow_le_pow_left (by omega) _

theorem cover_depth (hi : 1 < i) (ht : 4*i ≤ 2*(t+2))
    (hb : ∀ p, 0 < p → multiplier (p*i) ≤ b) :
    a (i^(2*(t+2))) ≤ 2^(b.factorial*(i*(2*(t+2)))) * a (i^(2*t))^i := by
  exact (cover_short hi (by omega) hb).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (term_mono (power_half_depth hi ht)) _))

theorem depth_budget (hi : 1 < i) (hc : 4*b.factorial ≤ c) :
    b.factorial*(i*(2*(t+2))) + c*i^t*i ≤ c*i^(t+2) := by
  have hu : t+2 ≤ 2*i^t := by
    have := Nat.lt_pow_self (n:=t) hi
    omega
  have hv := Nat.mul_le_mul_left (b.factorial*i*2) hu
  have hw := Nat.mul_le_mul_right (i*i^t) hc
  have hg := Nat.mul_le_mul_left (c*i^t*i) (by omega : 2 ≤ i)
  rw [Nat.pow_succ,Nat.pow_succ]
  nlinarith only [hv,hw,hg]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.power_half_depth
#print axioms A211384Rounding.LastFall.cover_depth
#print axioms A211384Rounding.LastFall.depth_budget
