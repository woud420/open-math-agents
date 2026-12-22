import A211384Track22ActualRecord

/-!
# Forcing the maximum into the first half of the interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem Summit.spare (h : Summit n r) (hn : 4096 ≤ n) (hk : 0 < k) :
    (8^k)^rank r < mass r^k := by
  rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_lt_pow_left (h.rate hn) hk.ne'

theorem Summit.two (h : Summit n r) (hx : 257 ≤ x) (hy : 257 ≤ y)
    (hx' : x ≤ n) (hy' : y ≤ n) :
    (mass x * mass y)^rank r ≤ mass r^(rank x + rank y) := by
  rw [Nat.mul_pow,Nat.pow_add]
  exact Nat.mul_le_mul (h.dominates _ hx hx') (h.dominates _ hy hy')

theorem Summit.below (h : Summit n r) (hn : 4096 ≤ n)
    (hx : 257 ≤ x) (hy : 257 ≤ y) (hx' : x ≤ n) (hy' : y ≤ n)
    (hk : 0 < k) (hs : k + (rank x + rank y) ≤ rank r) :
    8^k * (mass x * mass y) < mass r := by
  apply lt_of_not_ge
  intro he
  have hu := Nat.mul_lt_mul_of_pos_right (h.spare hn hk)
    (Nat.pow_pos (Nat.mul_pos (mass_pos (by omega : 0 < x)) (mass_pos (by omega : 0 < y)))
      (n:=rank r))
  rw [←Nat.mul_pow] at hu
  have hv := Nat.mul_le_mul_left (mass r^k) (h.two hx hy hx' hy')
  rw [←Nat.pow_add] at hv
  exact (hu.trans_le (hv.trans (Nat.pow_le_pow_right (mass_pos (by have := h.low; omega)) hs))).not_ge
    (Nat.pow_le_pow_left he _)

theorem product_mass {k : ℕ} (hs : a n ≤ (8^k * 2^35)*a x*a y) :
    mass n ≤ 8^k * (mass x * mass y) := by
  unfold mass
  apply le_trans (Nat.mul_le_mul_left _ hs)
  exact le_of_eq (by ac_rfl)

theorem Summit.half (h : Summit (x*y) r)
    (hx : 257 ≤ x) (hy : 257 ≤ y) (hs : a (x*y) ≤ 2^56*a x*a y) : 2*r < x*y := by
  have hx' := Nat.le_mul_of_pos_right x (by omega : 0 < y)
  have hy' := Nat.le_mul_of_pos_left y (by omega : 0 < x)
  have hn : 4096 ≤ x*y := le_trans (by decide : 4096 ≤ 257*257) (Nat.mul_le_mul hx hy)
  apply lt_of_not_ge
  intro he
  have hh := (rank_product hx hy).trans ((rank_mono he).trans (rank_double r))
  exact (h.below hn hx hy hx' hy' (by decide : 0 < 7) (by omega)).not_ge
    ((mass_mono h.high).trans (product_mass (k:=7) hs))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Summit.spare
#print axioms A211384Rounding.LastFall.Summit.two
#print axioms A211384Rounding.LastFall.Summit.below
#print axioms A211384Rounding.LastFall.product_mass
#print axioms A211384Rounding.LastFall.Summit.half
