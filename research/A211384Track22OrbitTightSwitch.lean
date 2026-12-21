import A211384Track22OrbitTightGap

/-!
# Forcing earlier growth across the transition between two kinds of crossing
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitStepWeight (t q : Nat) :=
  residual (a t) (a (q-1)*a q)

theorem OrbitBand.switch (h : OrbitBand k n b)
    (hl : k ≤ t*(q-1)) (hr : t*q < n) (hb : b ≤ a (q-1))
    (hq : a q = a (q-1) + 1) (hp : 1 < q) (ht : 0 < t)
    (hbig : (b-1)*a (q-1)+b < a n) (hsmall : a n ≤ (b-1)*a (r-1)+b) :
    orbitStepWeight t q * (a (q-1)*a q) < (b-1)*a (r-1) := by
  have ha := (h.avoid hl hr hb hq hp ht).resolve_left (Nat.not_le_of_lt hbig)
  have := Nat.le_mul_of_pos_left (a q) (positive ht)
  unfold orbitStepWeight
  omega

theorem OrbitBand.reset (h : OrbitBand k n b)
    (hl : k ≤ t*(q-1)) (hr : t*q < n) (hb : b ≤ a (q-1))
    (hq : a q = a (q-1) + 1) (hp : 1 < q) (ht : 0 < t)
    (hbig : (b-1)*a (q-1)+b < a n) (hsmall : a n ≤ (b-1)*a (r-1)+b)
    (hd : m*(b-1) ≤ orbitStepWeight t q*a (q-1)) :
    m*a q < a (r-1) := by
  have he := h.switch hl hr hb hq hp ht hbig hsmall
  have hx := Nat.mul_le_mul_right (a q) hd
  rw [Nat.mul_comm m, Nat.mul_assoc, Nat.mul_assoc] at hx
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hx he)

end A211384Rounding
#print axioms A211384Rounding.OrbitBand.switch
#print axioms A211384Rounding.OrbitBand.reset
