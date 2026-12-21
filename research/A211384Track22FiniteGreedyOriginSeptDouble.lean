import A211384Track22FiniteGreedyOriginSeptResult

/-!
# Fitting a string of doubling quotients above the opposite endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_sept_double (h : Peak p q z) (hz : 3≤z)
    (hf : 2^k*((q+1)*(z+1))≤p*q*z) :
    Q 2 ((z+1)/2)^k≤Q p (q*z) := by
  let d := (z+1)/2
  have hd : 1<d := by unfold d;omega
  have hi : 2*d≤z+1 := by unfold d;omega
  have he : q*z≤(2*q+1)*d := by
    have := Nat.mul_le_mul_left q (show z≤2*d by unfold d;omega)
    rw [Nat.mul_left_comm,←Nat.mul_assoc] at this
    rw [Nat.succ_mul]
    omega
  have hh := Nat.mul_le_mul_left (2^k) (Nat.mul_le_mul_left (q+1) hi)
  rw [←Nat.mul_assoc (q+1),show (q+1)*2=2*q+1+1 by omega] at hh
  have hu := h.before.repeat_odd hd (by omega : 0<2*q+1) (by omega)
    (m:=k) (v:=p*q*z-1) (by omega) (Nat.sub_lt (lt_of_lt_of_le (Nat.mul_pos
      (Nat.pow_pos (by decide : 0<2)) (Nat.mul_pos (by omega) (by omega))) hf) (by decide))
  have hq := h.pair.right.large
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q) (by omega : 0<z)))
  rw [quot,←Nat.mul_assoc p q]
  exact le_trans (Nat.mul_le_mul_left _ (term_mono he))
    (le_trans hu (term_mono (Nat.sub_le ..)))

theorem origin_sept_binary (hz : 3≤z)
    (ha : a (z-1)^(k+1)<c*a z) : a (z-1)^k<c*Q 2 ((z+1)/2) := by
  rw [Nat.pow_succ] at ha
  apply Nat.lt_of_mul_lt_mul_right (a:=a ((z+1)/2))
  rw [Nat.mul_assoc,quot]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono (by omega : (z+1)/2≤z-1)))
    (lt_of_lt_of_le ha (Nat.mul_le_mul_left _ (term_mono (by omega))))

theorem Peak.origin_sept_floor (h : Peak p q z) (hz : 3≤z)
    (hf : 2^k*((q+1)*(z+1))≤p*q*z) (ha : a (z-1)^(u+1)<c*a z) :
    a (z-1)^(u*k)<c^k*Q p z := by
  have hc := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt ha)
  rw [Nat.pow_mul]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (origin_sept_binary hz ha).le k)
  rw [Nat.mul_pow]
  exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (h.origin_sept_double hz hf) h.loss)
    (Nat.pow_pos hc)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_sept_double
#print axioms A211384Rounding.origin_sept_binary
#print axioms A211384Rounding.Peak.origin_sept_floor
