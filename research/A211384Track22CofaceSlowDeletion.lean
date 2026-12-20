import A211384Track22CofaceSlowEarlier

/-!
# A bound on each exceptional factor retaining the common part
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_earlier (h : Peak p q z) (hp : 60≤p) (hq : 60≤q)
    (hz : 24≤z) (hd : 1<d) (hu : d≤z) (hi : p≤2^i) :
    Q p d*Q p z^i≤(Q 3 z*Q p (q*z))^i := by
  have hn := Nat.mul_le_mul_right z (Nat.mul_le_mul_left p (by omega : 20≤q))
  rw [Nat.mul_comm p 20,Nat.mul_assoc 20] at hn
  have hv (t : Nat) (ht : d≤t) (hl : t<p*d) : Q 2 t*Q p z<Q 3 z*Q p (q*z) :=
    h.slow_peak_ratio hp hq hz (by omega) (Nat.le_trans (Nat.mul_le_mul_left 20
      (Nat.le_trans (Nat.le_of_lt hl) (Nat.mul_le_mul_left _ hu))) hn)
  have he := hv d (Nat.le_refl _) (lt_index (by omega : 1<p) (by omega))
  exact A211384Rounding.slow_earlier hd (by omega) hi (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (q_pos (by decide : 0<2) (by omega : 0<d))) (Nat.le_of_lt he)) hv

theorem Peak.slow_deletion (h : Peak p q (r*x)) (hp : 60≤p) (hq : 60≤q)
    (hz : 24≤r*x) (hr : 1<r) (hx : 1<x) (hi : p≤2^i) :
    cofaceFree p (r*x) x*Nat.gcd (Q p x) (Q r x)*Q p (r*x)^i≤
      (Q 3 (r*x)*Q p (q*(r*x)))^i := by
  rw [coface_free_eq (by omega : 0<p) (by omega : 0<x),residual_mul]
  exact h.slow_earlier hp hq hz hx (Nat.le_mul_of_pos_left _ (by omega)) hi

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_earlier
#print axioms A211384Rounding.Peak.slow_deletion
