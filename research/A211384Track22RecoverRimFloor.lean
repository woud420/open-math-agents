import A211384Track22RecoverRimDrop

/-!
# The exact lower multiple just below the later even term
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.close_round (h : FirstTilt n z (2*z+1) (3*z+1))
    (hc : CloseSteps z) :
    a (3*z+2) = (nextJump z+1)*(a (2*z)+1) - (a (2*z)-Q 3 z % Q 2 z*a z) := by
  obtain ⟨hd,_,_⟩ := h.close_remainder hc
  have hz := h.base
  have ht := Nat.mod_add_div (Q 3 z) (Q 2 z)
  rw [←hd] at ht
  have hg := Nat.mul_le_mul_right (a z)
    (Nat.mod_lt (Q 3 z) (q_pos (by decide : 0 < 2) (by omega : 0 < z))).le
  rw [quot] at hg
  have hh := congrArg (· * a z) ht
  rw [Nat.add_mul,Nat.mul_comm (Q 2 z),Nat.mul_assoc,quot,quot] at hh
  have hi := PowerLoss.strict_index (show 3*z+1 < 3*z+2 by omega)
  have hv : a (3*z+2) = a (3*z)+nextJump z+1 := by unfold nextJump;have := hc.2;omega
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem close_common
    (hc : CloseSteps z) (ht : 2*t=3*z) :
    Nat.gcd (a t) (a (t+1)) ∣ nextJump z+1 ∧
    Nat.gcd (a z) (a (t+1)) ∣ nextJump z+1 ∧
    Nat.gcd (a (2*z)) (a (t+1)) ∣ Q 3 z%Q 2 z*a z+(nextJump z+1) := by
  have hd : a (t+1) ∣ a (3*z+2) := divides (by
    rw [←ht,show 2*t+2=2*(t+1) by omega]
    exact Nat.dvd_mul_left ..)
  have hf : a (3*z+2) = a (3*z)+(nextJump z+1) := by
    have := PowerLoss.strict_index (show 3*z+1 < 3*z+2 by omega)
    unfold nextJump;have := hc.2;omega
  have hs (b : ℕ) (hb : a b ∣ a (3*z)) : Nat.gcd (a b) (a (t+1)) ∣ nextJump z+1 := by
    exact (Nat.dvd_add_right ((Nat.gcd_dvd_left ..).trans hb)).mp
      (hf ▸ ((Nat.gcd_dvd_right ..).trans hd))
  refine ⟨hs t (divides (by rw [←ht];exact Nat.dvd_mul_left ..)),
    hs z (divides (Nat.dvd_mul_left ..)),?_⟩
  have hh := congrArg (· * a z) (Nat.mod_add_div (Q 3 z) (Q 2 z))
  rw [Nat.add_mul,Nat.mul_comm (Q 2 z),Nat.mul_assoc,quot,quot] at hh
  have ht' : a (3*z+2) = Q 3 z/Q 2 z*a (2*z)+(Q 3 z%Q 2 z*a z+(nextJump z+1)) := by omega
  exact (Nat.dvd_add_right ((Nat.gcd_dvd_left ..).trans (Nat.dvd_mul_left ..))).mp
    (ht' ▸ ((Nat.gcd_dvd_right ..).trans hd))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.close_round
#print axioms A211384Rounding.LastFall.close_common
