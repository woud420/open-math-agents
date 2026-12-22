import A211384Track22ActualWindow

/-!
# The number of levels a single step can cross
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem row_gap (hp : 0 < p) (h : x ≤ y) :
    a (p*x) + (y-x)*a p ≤ a (p*y) := by
  induction y with
  | zero => have := Nat.eq_zero_of_le_zero h; subst x; simp
  | succ y ih =>
    by_cases he : x=y+1
    · subst x; simp
    have hu := ih (by omega)
    have ht := gap (Nat.mul_le_mul_left p (show y ≤ y+1 by omega))
    have hs : a (p*y) < a (p*(y+1)) := by
      rw [Nat.mul_succ] at ht ⊢
      omega
    have hd := Nat.dvd_sub (divides (Nat.dvd_mul_right p (y+1))) (divides (Nat.dvd_mul_right p y))
    have hc := Nat.le_of_dvd (by omega : 0 < a (p*(y+1)) - a (p*y)) hd
    rw [show y+1-x=y-x+1 by omega, Nat.add_mul,Nat.one_mul]
    omega

theorem cost (hp : 0 < p) (hi : 3 ≤ i) (hu : c ≤ Q p (i-1)) (hv : Q p i ≤ b) :
    c*a (i-1) + a p ≤ b*a i := by
  have hx := Nat.mul_le_mul_right (a (i-1)) hu
  have hy := Nat.mul_le_mul_right (a i) hv
  rw [quot] at hx hy
  have ht := row_gap hp (Nat.sub_le i 1)
  rw [show i-(i-1)=1 by omega,Nat.one_mul] at ht
  omega

theorem capacity (hp : 0 < p) (hi : 3 ≤ i) (hu : b+d ≤ Q p (i-1)) (hv : Q p i ≤ b) :
    d*a (i-1) + a p ≤ b*modulus i := by
  have he := cost hp hi hu hv
  have hh := Nat.mul_le_mul_left b (step_le hi)
  rw [Nat.add_mul] at he
  rw [Nat.mul_add] at hh
  omega

theorem Exit.capacity (h : Exit p y c i) (hp : 0 < p) (hi : 3 ≤ i) :
    (c-Q p i)*a (i-1)+a p ≤ Q p i*modulus i := by
  have hh := h.low i (Nat.le_refl _) h.upto
  exact LastFall.capacity hp hi (by have := h.high; omega) (Nat.le_refl _)

theorem Exit.greedy (h : Exit p y c i) (hp : 0 < p) (hi : 3 ≤ i) (ht : i ≤ t) (hy : t ≤ y) :
    c*a (i-1)+(t-(i-1))*a p ≤ (c-1)*a t := by
  have hl := Nat.mul_le_mul_right (a t) (show Q p t ≤ c-1 by have := h.low t ht hy; omega)
  have hr := Nat.mul_le_mul_right (a (i-1)) h.high
  rw [quot] at hl hr
  exact (Nat.add_le_add_right hr _).trans
    ((row_gap hp (show i-1 ≤ t by omega)).trans hl)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.row_gap
#print axioms A211384Rounding.LastFall.cost
#print axioms A211384Rounding.LastFall.capacity
#print axioms A211384Rounding.LastFall.Exit.capacity
#print axioms A211384Rounding.LastFall.Exit.greedy
