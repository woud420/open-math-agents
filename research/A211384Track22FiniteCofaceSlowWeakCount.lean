import A211384Track22FiniteCofaceSlowAll
import A211384Track22CofaceSlowWeakCap
import A211384Track22FiniteTieParentLength

/-!
# Exponential cost for large sides without a lower bound on slots
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_weak_count (h : Peak p q (w+1)) (hp : 60≤p) (hq : 60≤q)
    (hw : 26≤w) (hd : 3*Q p (q*(w+1))<2*Q p w) (hi : 0< i)
    (he : 4*i≤p) (hu : 16*i^2≤q) :
    3^i*a w<2^i*a (3*w) := by
  have hc : i≤q := by have := Nat.le_self_pow (by decide : (2:Nat)≠0) i;omega
  have hy := Nat.le_mul_of_pos_left w hi
  have hl : 20*(i*w)≤p*q*(w+1) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hc) (by omega)
  have hf := h.slow_weak_cap hp hq hw hd (by omega : 1< i*w) hl
  rw [Nat.mul_assoc 3] at hf
  have ht := h.before.walk_power (y:=q*(w+1)) (by omega : 1<w) h.pair.left
    (by omega : 2*(i+i)≤p) hi
    (Nat.mul_le_mul (by rw [show 4*((i+i)*(i+i))=16*i^2 by ring];exact hu : 4*((i+i)*(i+i))≤q)
      (show w≤w+1 by omega)) (by rw [Nat.mul_assoc p q]) (by rwa [Nat.mul_comm _ 3] :
        Q p (q*(w+1))*3<2*Q p w)
  have ha : 3^i≤2^i*Q 2 (i*w) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i*w))
    rw [Nat.mul_assoc,quot,←Nat.mul_assoc 2,Nat.two_mul]
    exact ht
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ ha)
  rw [Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega : Q 2 (i*w)*a w<a (3*w)) (Nat.pow_pos (by decide))

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_weak_count
