import A211384Track22InterpTop
import A211384Track22InterpShiftTwelve

/-!
# Fitting a full doubling below the predecessor at sides at least five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.back_four (h : Peak p q z) (hz : 120≤z) (hp : 5≤p) :
    12*a z≤Q p (q*z)*a (z-1) := by
  let d := (z+3)/4
  have hd : 1<d ∧ z≤4*d ∧ 4*d≤z+3 := by unfold d;omega
  have hq := h.pair.right.large
  have hw := Nat.mul_le_mul_left q hd.2.1
  have hv := Nat.mul_le_mul_left q hd.2.2
  rw [Nat.mul_left_comm] at hw
  rw [Nat.mul_left_comm,Nat.mul_add] at hv
  have hx := Nat.mul_le_mul_right (q*z) hp
  have hu := Nat.mul_le_mul_left q hz
  have hi := Nat.mul_le_mul_right z hq
  rw [Nat.mul_comm q 120] at hu
  have ht : a z≤Q p (q*z)*a d := by
    apply h.before.interp_top hd.1 (by decide : 0<4) (by omega : 0<4*q+1) (.inr (by omega))
      hd.2.1 _ _ (by omega)
    · rw [Nat.succ_mul,Nat.mul_assoc];omega
    rw [Nat.succ_mul (4*q),Nat.mul_assoc 4 q,Nat.mul_assoc p q]
    omega
  have hh := h.before.shift_twelve (by unfold d;omega : 29≤d) (by rw [Nat.mul_assoc];omega)
  have hh' := Nat.mul_le_mul_right (a d) hh
  rw [quot] at hh'
  exact Nat.le_trans (Nat.mul_le_mul_left _ ht) (by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans hh' (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Peak.back_four
