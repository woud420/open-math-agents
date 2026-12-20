import A211384Track22FiniteCofaceSlowDescent
import A211384Track22CofaceSlowWeak

/-!
# The actual quotient loss to a power is smaller than the tripling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_ratio_count (h : Peak p q z) (hp : 60≤p) (hq : 60≤q)
    (hz : 24≤z) (hi : 0< i) (he : 4*i≤p) (hu : 16*i^2≤q) :
    Q p z^(i+1)<Q 3 z*Q p (q*z)^(i+1) := by
  have hc : i≤q := by have := Nat.le_self_pow (by decide : (2:Nat)≠0) i;omega
  have hy := Nat.le_mul_of_pos_left z hi
  have hl : 20*(i*z)≤p*q*z := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hc)
  have hf := h.slow_peak_ratio hp hq hz (by omega : 1< i*z) hl
  have hw := h.before.slow_weak (y:=q*z) (by omega : 1<z) h.pair.left
    (by omega : 2*(i+i)≤p) hi
    (Nat.mul_le_mul_right z (by rw [show 4*((i+i)*(i+i))=16*i^2 by ring];exact hu))
    (by rw [Nat.mul_assoc p q])
  have ha : Q p z^i≤Q p (q*z)^i*Q 2 (i*z) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i*z))
    rw [Nat.mul_assoc,quot,←Nat.mul_assoc 2, Nat.two_mul]
    exact hw
  rw [Nat.pow_succ,Nat.pow_succ]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ha)
  rw [Nat.mul_assoc _ (Q 2 _),Nat.mul_left_comm (Q 3 z)]
  exact Nat.mul_lt_mul_of_pos_left hf
    (Nat.pow_pos (q_pos (by omega) (Nat.mul_pos (by omega) (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_ratio_count
