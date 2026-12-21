import A211384Track22OrbitTightCharge

/-!
# A prime step seen in reverse at two different scales
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

structure OrbitBackCross (p t q : Nat) : Prop where
  large : p < q
  unit : a q = a (q-1) + 1
  left : (p-1)*p ≤ t*q
  right : (t+1)*(q-1) < p*p

theorem OrbitBackCross.ordered (h : OrbitTight p) (c : OrbitBackCross p t q) :
    t*q < (t+1)*(q-1) := by
  have := h.large
  have := c.large
  have he : t+1 < p := Nat.lt_of_not_ge fun ht =>
    Nat.not_le_of_lt c.right (Nat.mul_le_mul ht (by omega))
  have hr : t*q = t*(q-1)+t := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  rw [Nat.succ_mul]
  omega

theorem OrbitTight.reverse (h : OrbitTight p) (c : OrbitBackCross p t q) :
    Q (t+1) (q-1) = Q t q + 1 := by
  have hp := h.large
  have hq := c.large
  have he := OrbitBackCross.ordered h c
  have hh := gap (Nat.le_of_lt he)
  have hn := h.narrow c.left c.right
  have hg := h.short (by omega : p ≤ q) (Nat.lt_trans he c.right)
  have hy := term_mono (by omega : p ≤ q-1)
  have ht := quot t q
  rw [c.unit, Nat.mul_add, Nat.mul_one] at ht
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro hm
    have := Nat.mul_le_mul_right (a (q-1)) (show Q t q+2 ≤ Q (t+1) (q-1) from hm)
    rw [Nat.add_mul, quot] at this
    omega
  · apply Nat.lt_of_not_ge
    intro hm
    have := Nat.mul_le_mul_right (a (q-1)) hm
    rw [quot] at this
    omega

theorem OrbitTight.reverse_width (h : OrbitTight p) (c : OrbitBackCross p t q) :
    a (t*q) + a (q-1) = a ((t+1)*(q-1)) + Q t q := by
  rw [← quot t q, ← quot (t+1) (q-1), h.reverse c, c.unit, Nat.mul_add,
    Nat.mul_one, Nat.succ_mul]
  omega

theorem OrbitTight.reverse_cap (h : OrbitTight p) (c : OrbitBackCross p t q) :
    a (q-1) < a p + Q t q ∧ a q < 2*a p := by
  have hp := c.large
  have := h.short (Nat.le_of_lt hp) (Nat.lt_trans (OrbitBackCross.ordered h c) c.right)
  have := h.narrow c.left c.right
  have := h.reverse_width c
  have := c.unit
  omega

end A211384Rounding
#print axioms A211384Rounding.OrbitTight.reverse
#print axioms A211384Rounding.OrbitTight.reverse_width
#print axioms A211384Rounding.OrbitTight.reverse_cap
