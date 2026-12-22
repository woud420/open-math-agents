import A211384Track22FinitePowerSquareProgression

/-!
# Propagating exactness to earlier primes

Each odd prime t<p whose product a(t)a(t−1) is at least
half the square must have that product exact. This only
uses the square upper bound and primality of t.
-/

namespace A211384Rounding.PowerLoss

variable {p s t i k b n : ℕ}

def adjacentExact (t : ℕ) := a (t*(t-1)) = a t*a (t-1)

theorem preceding_exact (ht : t.Prime) (ht₃ : 3 ≤ t)
    (hi : t*(t-1) < n) (ha : a n ≤ 2*(a t*a (t-1))) :
    adjacentExact t :=
  tight_middle ht ht₃ (lt_of_lt_of_le (strict_index hi) ha)

theorem earlier_high (he : a (p^2) = a p^2)
    (ht : t.Prime) (ht₃ : 3 ≤ t) (hl : t < p)
    (ha : a p^2 ≤ 2*(a t*a (t-1))) : adjacentExact t := by
  have h : t*(t-1) < p^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_le_of_lt hl.le (by omega) (by omega)
  exact preceding_exact ht ht₃ h (by rwa [he])

theorem earlier_near (he : a (p^2) = a p^2)
    (ht : t.Prime) (ht₃ : 3 ≤ t) (hl : t < p)
    (ha : 3*a p+4 ≤ 4*a t) : adjacentExact t := by
  have h := prime_step (prime_iff.mpr ht) ht₃
  have h₀ : 3*a p ≤ 4*a (t-1) := by omega
  have h₁ := Nat.mul_le_mul ha h₀
  apply earlier_high he ht ht₃ hl
  nlinarith

theorem adjacent_row (ht : t.Prime) (ht₃ : 3 ≤ t) (he : adjacentExact t)
    (hd : b ∣ t-1) : Q b t ∣ a t-1 := by
  have hs := prime_step (prime_iff.mpr ht) ht₃
  have h := divides (Nat.mul_dvd_mul hd (dvd_refl t))
  rw [Nat.mul_comm (t-1),he,← quot b t,Nat.mul_comm (a t)] at h
  rw [hs,Nat.add_sub_cancel]
  exact Nat.dvd_of_mul_dvd_mul_right (positive ht.pos) h

theorem adjacent_square (ht : t.Prime) (ht₃ : 3 ≤ t)
    (hn : ¬Earlier (p^2)) (hl : t < p) (h₇ : 7 ≤ t) :
    (a t+1)*a t ≤ a (t^2) := by
  have hd := divides (dvd_pow_self t (by decide : (2 : ℕ) ≠ 0))
  obtain ⟨k,hk⟩ := hd
  have hh := (square_bounds ht ht₃).1
  have hp := strict_index (show t^2-1 < t^2 by
    have := Nat.pow_pos (n:=2) ht.pos
    omega)
  have hs := prime_step (prime_iff.mpr ht) ht₃
  have hm : a (t-1) < k :=
    Nat.lt_of_mul_lt_mul_left (show a t*a (t-1) < a t*k by omega)
  have he : k ≠ a t := by
    intro hw
    have ha : a (t^2) = a t^2 := by rw [hk,hw,sq]
    have hb := sq_jump (g:=1) (R:=a t) ht.one_lt (by decide)
      (ht.one_lt.trans (above ht.one_lt)) (by rw [Nat.one_mul])
      (by rw [Nat.one_mul,hs,Nat.add_sub_cancel]) (by rw [Nat.one_mul,ha])
    exact hn (earlier_square h₇ (Nat.pow_lt_pow_left hl (by decide)) hb)
  rw [hk,Nat.mul_comm _ k]
  exact Nat.mul_le_mul_right _ (by omega)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.earlier_high
#print axioms A211384Rounding.PowerLoss.adjacent_square
