import A211384Track22InterpTieEven
import A211384Track22InterpTiePrice

/-!
# A strict fall at every proper odd deletion, followed by a fall at a doubling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_scale (h : Peak 2 q z) (hw : Widest 2 q z) (hq : z<q)
    (hd : 1<d) (ho : ¬2∣d) (hr : z=d*x) :
    Q 2 (q*x)<Q 2 z := by
  have hz := h.base
  have hq' := h.pair.right.large
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<d*x)
  obtain ⟨r,hp,t,hv⟩ := prime_factor hd
  have ht := Nat.pos_of_mul_pos_left (by omega : 0<r*t)
  have hy := Nat.mul_pos ht hx
  have hk := hp.large
  have hr' : r≠2 := fun he=>ho (by rw [hv,he];exact Nat.dvd_mul_right ..)
  have ho' : ¬2∣t := fun he=>ho (by rw [hv];exact Nat.dvd_mul_left_of_dvd he _)
  rw [hv,Nat.mul_assoc] at hr
  subst z
  have ha := Nat.le_mul_of_pos_right r hy
  have hh := hw.strict h hp hy (.inr hr') (by omega)
  have hu := lt_index hk hy
  have hl := Nat.mul_lt_mul_of_pos_left hu (by omega : 0<2*q)
  rw [Nat.mul_assoc 2 q (t*x),Nat.mul_left_comm q t x] at hl
  rw [Nat.mul_left_comm q t x] at hh
  exact Nat.lt_of_le_of_lt (h.before.scale twoPrime
    (Nat.lt_of_lt_of_le hq' (Nat.le_mul_of_pos_right q hx)) ht (.inr ho') hl) hh

theorem tie_doubling (hq : Q 2 (2^k*q)<Q 2 q) :
    ∃ j, j<k ∧ Q 2 (2*(2^j*q))<Q 2 (2^j*q) := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.one_mul] at hq;omega
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hq
    by_cases ht : Q 2 (2^k*q)<Q 2 q
    · obtain ⟨j,hj,hd⟩ := ih ht
      exact ⟨j,by omega,hd⟩
    exact ⟨k,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_scale
#print axioms A211384Rounding.tie_doubling
