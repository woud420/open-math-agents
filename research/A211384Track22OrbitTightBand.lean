import A211384Track22Raise
import A211384Track22Spacing

/-!
# Exact-square endpoints and the multiplier in a narrow band
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

structure OrbitTight (p : Nat) : Prop where
  prime : IsPrime p
  large : 3 ≤ p
  eq : a (p*p) = a p * a p

theorem OrbitTight.window (h : OrbitTight p) :
    a ((p-1)*p) + a p = a (p*p) := by
  have hu := prime_step h.prime h.large
  have hd := divides (Nat.dvd_mul_right (p-1) p)
  rw [← quot] at hd
  have ht : a (p-1) ∣ Q (p-1) p := by
    rw [hu, Nat.mul_add, Nat.mul_one] at hd
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_left _ _)).mpr hd
  have hl := Nat.le_of_dvd (q_pos (by have := h.large; omega) (by have := h.large; omega)) ht
  have hg := Nat.mul_lt_mul_of_pos_right (show p-1 < p by have := h.large; omega)
    (show 0 < p by have := h.large; omega)
  have hq := gap (Nat.le_of_lt hg)
  rw [h.eq, ← quot] at hq
  have hs : Q (p-1) p < a p := Nat.lt_of_mul_lt_mul_right (by omega : Q (p-1) p * a p < a p * a p)
  rw [h.eq, ← quot, ← Nat.succ_mul, show (Q (p-1) p).succ = a p by omega]

theorem OrbitTight.narrow (h : OrbitTight p)
    (hl : (p-1)*p ≤ i) (hr : j < p*p) : a j < a i + a p := by
  have := h.window
  have := gap (Nat.le_of_lt hr)
  have := term_mono hl
  omega

theorem OrbitTight.order (h : OrbitTight p) (hp : p ≤ x) (hx : x ≤ y)
    (hl : (p-1)*p ≤ t*x) (hr : u*y < p*p) : Q u y ≤ Q t x := by
  have hs := h.narrow hl hr
  have ha := term_mono hp
  apply Nat.le_of_not_lt
  intro hu
  have hh := Nat.mul_le_mul (show Q t x + 1 ≤ Q u y from hu) (term_mono hx)
  rw [Nat.add_mul, Nat.one_mul, quot, quot] at hh
  omega

end A211384Rounding
#print axioms A211384Rounding.OrbitTight.window
#print axioms A211384Rounding.OrbitTight.narrow
#print axioms A211384Rounding.OrbitTight.order
