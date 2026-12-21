import A211384Track22OrbitTightReverse

/-!
# A quadratic lower bound for any step viewed in reverse
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OrbitTight.back_jump (h : OrbitTight p) (hx : x ≤ y)
    (hl : (p-1)*p ≤ t*y) (hm : t*y < u*x) (hr : u*x < p*p)
    (hd : a y = a x + d) :
    a x < a p + Q t y*d := by
  have hg := gap (Nat.le_of_lt hm)
  have hb := h.narrow hl hr
  have hv := quot t y
  rw [hd, Nat.mul_add] at hv
  have hk : Q t y < Q u x := by
    apply Nat.lt_of_not_ge
    intro hu
    have := Nat.mul_le_mul hu (term_mono hx)
    rw [quot, quot] at this
    omega
  have hz := Nat.mul_le_mul_right (a x) (show Q t y+1 ≤ Q u x from hk)
  rw [Nat.add_mul, Nat.one_mul, quot] at hz
  omega

theorem OrbitTight.back_quadratic (h : OrbitTight p) (hp : p ≤ x) (hx : x ≤ y)
    (hl : (p-1)*p ≤ t*y) (hm : t*y < u*x) (hr : u*x < p*p)
    (hd : a y = a x + d) :
    (a x - a p)*a y < a p*a p*d := by
  have ha := h.back_jump hx hl hm hr hd
  have hh := term_mono hp
  have hg := gap (Nat.le_of_lt (Nat.lt_trans hm hr))
  rw [h.eq, ← quot t y] at hg
  have hv := Nat.mul_lt_mul_of_pos_right (show a x - a p < Q t y*d by omega)
    (positive (by have := h.large; omega : 0 < y))
  rw [Nat.mul_right_comm (Q t y) d] at hv
  exact Nat.lt_of_lt_of_le hv (Nat.mul_le_mul_right d (by omega))

theorem OrbitTight.back_greedy (h : OrbitTight p) (hp : p < q)
    (hl : (p-1)*p ≤ t*q) (hm : t*q < u*(q-1)) (hr : u*(q-1) < p*p) :
    (a (q-1) - a p)*a q < a p*a p*modulus q := by
  have := h.large
  have := term_mono (show q-1 ≤ q by omega)
  have := step_le (by omega : 3 ≤ q)
  have hb := h.back_quadratic (by omega : p ≤ q-1) (by omega) hl hm hr
    (show a q = a (q-1) + (a q-a (q-1)) by omega)
  exact Nat.lt_of_lt_of_le hb (Nat.mul_le_mul_left _ (by omega))

end A211384Rounding
#print axioms A211384Rounding.OrbitTight.back_jump
#print axioms A211384Rounding.OrbitTight.back_quadratic
#print axioms A211384Rounding.OrbitTight.back_greedy
