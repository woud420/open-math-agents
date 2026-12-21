import A211384Track22OrbitTightBand

/-!
# A prime crossing determines the entire increment, including the factor from its scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

structure OrbitCross (p t q : Nat) : Prop where
  large : p < q
  unit : a q = a (q-1) + 1
  start : (p-1)*p ≤ t*(q-1)
  stop : t*q < p*p

theorem OrbitTight.short (h : OrbitTight p) (hp : p ≤ x)
    (hr : t*x < p*p) : Q t x < a p := by
  have ha := gap (Nat.le_of_lt hr)
  rw [h.eq, ← quot] at ha
  apply Nat.lt_of_not_ge
  intro he
  have := Nat.mul_le_mul he (term_mono hp)
  omega

theorem OrbitTight.rigid (h : OrbitTight p) (c : OrbitCross p t q) :
    Q t (q-1) = Q t q := by
  have hp := h.large
  have hq := c.large
  have hs := h.order (by omega : p ≤ q-1) (by omega) c.start c.stop
  have ha := h.short (by omega : p ≤ q-1)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left t (by omega : q-1 ≤ q)) c.stop)
  have hv := term_mono (Nat.le_of_lt hq)
  have ht : 0 < t := by
    by_cases he : t = 0
    · have := c.start
      rw [he, Nat.zero_mul] at this
      have := Nat.mul_pos (by omega : 0 < p-1) (by omega : 0 < p)
      omega
    · omega
  exact Nat.le_antisymm (unit_carry ht (by omega) c.unit (by omega) (Nat.le_refl _)) hs

theorem OrbitTight.width (h : OrbitTight p) (c : OrbitCross p t q) :
    a (t*(q-1)) + Q t q = a (t*q) := by
  rw [← quot t (q-1), ← quot t q, h.rigid c, c.unit, Nat.mul_add, Nat.mul_one]

theorem OrbitTight.scale_divides (h : OrbitTight p) (c : OrbitCross p t q) :
    a t ∣ Q t q := by
  apply (Nat.dvd_add_iff_right (divides (Nat.dvd_mul_right t (q-1)))).mpr
  rw [h.width c]
  exact divides (Nat.dvd_mul_right ..)

end A211384Rounding
#print axioms A211384Rounding.OrbitTight.rigid
#print axioms A211384Rounding.OrbitTight.width
#print axioms A211384Rounding.OrbitTight.scale_divides
