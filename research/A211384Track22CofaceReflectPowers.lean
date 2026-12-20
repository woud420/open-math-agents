import A211384Track22CofaceReflectRepeat

/-!
# Simultaneous powers of the predecessor in all small deletion bounds
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem reflect_doubling (hz : 3≤z) (ht : a (z-1)^2<a z) :
    a (z-1)<Q 2 ((z+1)/2) := by
  apply Nat.lt_of_mul_lt_mul_right (a:=a ((z+1)/2))
  rw [quot]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (term_mono (by omega : (z+1)/2≤z-1)))
    (Nat.lt_of_lt_of_le (by rwa [←Nat.pow_two]) (term_mono (by omega)))

theorem Peak.reflect_powers (h : Peak p q z) (hz : 20≤z) (ht : a (z-1)^2<a z)
    (hr : 1<r) (hd : r∣z) (ho : p≠2 ∨ ¬2∣r)
    (hk : 0<k) (hu : 2^(k+1)≤u+1) (hq : 4*(u*r)≤3*q) :
    a (z-1)^k<cofaceFree q z (z/r) := by
  obtain ⟨x,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ (by omega : 0<r)]
  exact Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left (reflect_doubling (by omega) ht) (by omega))
    (h.reflect_repeat hr (Nat.pos_of_mul_pos_left (by omega : 0<r*x)) ho hz hu hq)

end A211384Rounding
#print axioms A211384Rounding.reflect_doubling
#print axioms A211384Rounding.Peak.reflect_powers
