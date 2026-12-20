import A211384Track22CofaceReflectAt

/-!
# A simultaneous lower bound on all small deletion factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.reflect_all_factors (h : Peak p q (r*x)) (hr : 1<r) (hx : 0<x)
    (ho : p≠2 ∨ ¬2∣r) (hz : 20≤r*x) (hq : 3*r≤q) :
    a (r*x)≤cofaceFree q (r*x) x*a ((r*x+1)/2) := by
  have ha := h.reflect_tall hr hx ho hz hq
  have he := Nat.le_of_dvd (positive (by omega : 0<r*x))
    (Nat.gcd_dvd_right (a (q*x)) (a (r*x)))
  rw [Nat.pow_two,←residual_mul (a (q*x)) (a (r*x)),Nat.mul_right_comm] at ha
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans ha (Nat.mul_le_mul_left _ he))
    (positive (by omega : 0<r*x))

theorem Peak.reflect_at_height (h : Peak p q z) (hz : 20≤z)
    (hc : a (z-1)^(k+1)<b*a z) (hr : 1<r) (hd : r∣z)
    (ho : p≠2 ∨ ¬2∣r) (hq : 3*r≤q) :
    a (z-1)^k<b*cofaceFree q z (z/r) := by
  obtain ⟨x,rfl⟩ := hd
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  rw [Nat.mul_div_cancel_left _ (by omega : 0<r)]
  apply Nat.lt_of_mul_lt_mul_right (a:=a (r*x-1))
  rw [←Nat.pow_succ,Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le hc (Nat.mul_le_mul_left _
    (Nat.le_trans (h.reflect_all_factors hr hx ho hz hq)
      (Nat.mul_le_mul_left _ (term_mono (by omega)))))

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_all_factors
#print axioms A211384Rounding.Peak.reflect_at_height
