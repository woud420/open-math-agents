import A211384Track22OrbitInsetBoth
import A211384Track22CofaceFactor

/-!
# An explicit lower bound on the exceptional factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_inset_free_test (hz : 0 < z)
    (hh : b*a z < a (q*x)) : b < cofaceFree q z x := by
  have hg := Nat.le_of_dvd (positive hz) (Nat.gcd_dvd_right (a (q*x)) (a z))
  have he := Nat.mul_le_mul_left (cofaceFree q z x) hg
  unfold cofaceFree at *
  rw [residual_mul] at he
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hh he)

theorem Prior.orbit_inset_free (h : Prior n) (hz : 11 ≤ z) (hy : 4 ≤ y)
    (ht : (z-1)*(y-1) ≤ q*x) (hn : q*x < n) :
    2*a y < cofaceFree q z x := by
  apply orbit_inset_free_test (by omega)
  apply Nat.lt_of_lt_of_le _ (term_mono ht)
  rw [Nat.mul_assoc]
  have hi := Nat.lt_of_le_of_lt ht hn
  rcases Nat.le_total z y with hl|hl
  · rw [Nat.mul_comm (z-1)] at hi ⊢
    exact h.orbit_inset_both (by omega) hl (by omega) (by omega) hi
  rw [Nat.mul_comm (a y)]
  exact h.orbit_inset_both hy hl (by omega) (by omega) hi

theorem Peak.orbit_inset_free (h : Peak p q (r*x)) (hz : 11 ≤ r*x)
    (hy : 3*r ≤ q) :
    2*a (q*x/(r*x-1)+1) < cofaceFree q (r*x) x := by
  have hr := Nat.pos_of_mul_pos_right (by omega : 0 < r*x)
  have hx := Nat.pos_of_mul_pos_left (by omega : 0 < r*x)
  have hu : 3 ≤ q*x/(r*x-1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hy
  apply h.before.orbit_inset_free hz (by omega)
  · rw [Nat.add_sub_cancel]
    exact Nat.mul_div_le ..
  rw [Nat.mul_assoc p]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.le_mul_of_pos_left _ hr))
    (lt_index h.pair.left.large (Nat.mul_pos (by have := h.pair.right.large; omega) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.orbit_inset_free_test
#print axioms A211384Rounding.Prior.orbit_inset_free
#print axioms A211384Rounding.Peak.orbit_inset_free
