import A211384Track22FiniteTieBoostEnd
import A211384Track22FinitePackPrice

/-!
# Removing the ceiling from the amplified quotient estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_weight (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b) (hq : z<q) :
    Q z q ≤ (Q 2 z*Q 2 (z-1))^(3*Nat.log 2 z-1) := by
  have hh := term_mono (by omega : z≤2*(z-1))
  rw [←quot] at hh
  have ht := pack_ceiling_price hz (by decide : 0<1) (by rwa [Nat.one_mul])
  exact Nat.le_trans (h.pack_log hz hb hs hf hq) (Nat.pow_le_pow_left (by omega) _)

theorem tie_remove_weight (hx : 0<x) (hy : 0<y)
    (hk : 4*t≤k+1) (ht : 0<t) (he : x^k*y≤(y^2)^k*(y*x)^t) :
    x ≤ y^3 := by
  by_contra! hh
  have hu : t<k := by omega
  have hv : y^(3*(k-t))<x^(k-t) := by
    rw [Nat.pow_mul];exact Nat.pow_lt_pow_left hh (by omega)
  have hw := Nat.mul_lt_mul_of_pos_right hv (Nat.mul_pos (Nat.pow_pos (n:=t) hx) hy)
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel (by omega : t≤k)] at hw
  have ha := Nat.lt_of_mul_lt_mul_right (a:=x^t) (show
      y^(3*(k-t)+1)*x^t < y^(2*k+t)*x^t from by
    rw [Nat.pow_succ,Nat.mul_right_comm, Nat.pow_add (m:=2*k),Nat.mul_assoc (y^(2*k)),
      ←Nat.mul_pow, Nat.pow_mul y 2 k]
    exact Nat.lt_of_lt_of_le hw he)
  exact Nat.not_le_of_lt ha (Nat.pow_le_pow_right hy (by omega))

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_weight
#print axioms A211384Rounding.tie_remove_weight
