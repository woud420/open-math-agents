import A211384Track22ActualMaximal

/-!
# Factoring the cost through the rank of a divisor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem Boundary.budget (h : Boundary r t) (g : Summit n r) (hn : 4096 ≤ n)
    (hu : a t ≤ Q 2 t * u) (hw : w ^ rank r < mass r ^ (rank r - 8)) :
    w < 2^35 * u :=
  lt_of_not_ge fun he => hw.not_ge
    ((h.required (by have := (g.large hn).1; omega) hu).trans (Nat.pow_le_pow_left he _))

theorem Boundary.single (h : Boundary r t) (g : Summit n r) (hn : 4096 ≤ n)
    (hu : a t ≤ Q 2 t * u) (hx : 257 ≤ x) (hx' : x ≤ r) (hk : 0 < k)
    (hs : rank x + (8+k) ≤ rank r) : 8^k * a x < u := by
  have ha := Nat.mul_lt_mul_of_pos_left (g.spare hn hk)
    (Nat.pow_pos (mass_pos (by omega : 0 < x)) (n:=rank r))
  have hb := ha.trans_le (Nat.mul_le_mul_right _ (g.dominates _ hx (hx'.trans g.high)))
  rw [←Nat.mul_pow,←Nat.pow_add] at hb
  have hh := h.budget g hn hu
    (hb.trans_le (Nat.pow_le_pow_right (mass_pos (by omega)) (by omega)))
  rw [mass,Nat.mul_assoc,Nat.mul_comm (a x)] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

theorem Boundary.pair (h : Boundary r t) (g : Summit n r) (hn : 4096 ≤ n)
    (hu : a t ≤ Q 2 t * u) (hx : 257 ≤ x) (hy : 257 ≤ y) (hs : x*y ≤ r) :
    a x * a y < u := by
  have hx' := (Nat.le_mul_of_pos_right x (by omega : 0 < y)).trans hs
  have hy' := (Nat.le_mul_of_pos_left y (by omega : 0 < x)).trans hs
  have hs' := (rank_product hx hy).trans (rank_mono hs)
  have hp := Nat.mul_lt_mul_of_pos_right (show a x < mass x by
    change a x < 2^35*a x
    have := positive (by omega : 0 < x); omega) (mass_pos (by omega : 0 < y))
  have ha := (Nat.pow_lt_pow_left hp (rank_pos g.low).ne').trans_le
    (g.two hx hy (hx'.trans g.high) (hy'.trans g.high))
  have hh := h.budget g hn hu
    (ha.trans_le (Nat.pow_le_pow_right (mass_pos (by omega)) (by omega)))
  rw [mass,Nat.mul_left_comm] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Boundary.budget
#print axioms A211384Rounding.LastFall.Boundary.single
#print axioms A211384Rounding.LastFall.Boundary.pair
