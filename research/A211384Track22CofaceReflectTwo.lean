import A211384Track22CofaceReflectTwoFit

/-!
# All deletions strictly below half the opposite side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.reflect_two (h : Peak p q (r*x)) (hr : 1<r) (hx : 4≤x)
    (ho : p≠2 ∨ ¬2∣r) (hq : 2*r<q) :
    a (r*x)^2≤a (q*x)*a (r*x-1) := by
  obtain ⟨v,t,hv,hv',ht,ht',ha,hb,hw⟩ := reflect_two_fit h.pair.left.large hr hx hq
  rw [Nat.pow_two]
  exact Nat.le_trans (h.reflect_at hr (by omega) ho (by decide : 0<2) hv (.inr hv') ht ha hb hw)
    (Nat.mul_le_mul_left _ (term_mono (by omega)))

theorem Peak.reflect_two_part (h : Peak p q (r*x)) (hr : 1<r) (hx : 4≤x)
    (ho : p≠2 ∨ ¬2∣r) (hq : 2*r<q) :
    a (r*x)≤cofaceFree q (r*x) x*a (r*x-1) := by
  have ha := h.reflect_two hr hx ho hq
  have hz := Nat.mul_pos (by omega : 0<r) (by omega : 0<x)
  have he := Nat.le_of_dvd (positive hz) (Nat.gcd_dvd_right (a (q*x)) (a (r*x)))
  rw [Nat.pow_two,←residual_mul (a (q*x)) (a (r*x)),Nat.mul_right_comm] at ha
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans ha (Nat.mul_le_mul_left _ he)) (positive hz)

theorem Peak.reflect_tail (h : Peak p q (r*x)) (hr : 1<r) (hx : 4≤x)
    (ho : p≠2 ∨ ¬2∣r) (hq : 2*r<q) (hc : a (r*x-1)^2<a (r*x)) :
    a (r*x-1)<cofaceFree q (r*x) x := by
  rw [Nat.pow_two] at hc
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hc (h.reflect_two_part hr hx ho hq))

end A211384Rounding
#print axioms A211384Rounding.Peak.reflect_two
#print axioms A211384Rounding.Peak.reflect_two_part
#print axioms A211384Rounding.Peak.reflect_tail
