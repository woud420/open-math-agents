import A211384Track22FiniteCofaceSlowRatio

/-!
# Simultaneous bounds for the predecessor drop and the actual loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_both (h : Peak p q (w+1)) (hp : 60≤p) (hq : 60≤q)
    (hw : 26≤w) (hi : 0< i) (he : 4*i≤p) (hu : 16*i^2≤q)
    (hd : Q p (w+1)*k<b*Q p w) (hk : 0<k) :
    k^(i+1)*Q p (w+1)^i*a w<b^(i+1)*Q p (q*(w+1))^i*a (3*w) := by
  have hc : i≤q := by have := Nat.le_self_pow (by decide : (2:Nat)≠0) i;omega
  have hy := Nat.le_mul_of_pos_left w hi
  have hl : 20*(i*w)≤p*q*(w+1) := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hc) (by omega)
  have hf := h.slow_cap hp hq (by omega) hk hd (by omega : 1< i*w) hl
  have ht := h.before.slow_weak (y:=q*(w+1)) (by omega : 1<w) h.pair.left
    (by omega : 2*(i+i)≤p) hi
    (Nat.mul_le_mul (by rw [show 4*((i+i)*(i+i))=16*i^2 by ring];exact hu : 4*((i+i)*(i+i))≤q)
      (show w≤w+1 by omega)) (by rw [Nat.mul_assoc p q])
  have ha : Q p w^i≤Q p (q*(w+1))^i*Q 2 (i*w) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i*w))
    rw [Nat.mul_assoc,quot,←Nat.mul_assoc 2,Nat.two_mul]
    exact ht
  have hv := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hd) i) (by
    rw [Nat.mul_pow];exact Nat.mul_le_mul_left _ ha :
    (b*Q p w)^i≤b^i*(Q p (q*(w+1))^i*Q 2 (i*w)))
  have hpw := q_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<q) (by omega : 0<w+1))
  have hb := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hd)
  calc
    _ = (Q p (w+1)*k)^i*(k*a w) := by rw [Nat.mul_pow,Nat.pow_succ];ring
    _ ≤ _ := Nat.mul_le_mul_right _ hv
    _ = b^i*Q p (q*(w+1))^i*(k*Q 2 (i*w)*a w) := by ac_rfl
    _ < b^i*Q p (q*(w+1))^i*(b*a (3*w)) :=
      Nat.mul_lt_mul_of_pos_left hf (Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos hpw))
    _ = _ := by rw [Nat.pow_succ];ring

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_both
