import A211384Track22ActualPace
import A211384Track22FinitePowerProductEight

/-!
# A large loss with both factors prescribed by a short interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem exact_odd (hp : p.Prime) (hl : 7 ≤ p) (he : a (p^2) = a p^2) :
    ¬ 2 ∣ a p := by
  have hs := prime_step (prime_iff.mpr hp) (by omega)
  have hu := sq_jump (g:=1) (R:=a p) hp.one_lt (by decide)
    (hp.one_lt.trans (above hp.one_lt)) (by rw [Nat.one_mul])
    (by rw [Nat.one_mul,hs,Nat.add_sub_cancel]) (by rw [Nat.one_mul,he])
  have hv := twenty_four_prev hp hl
  intro h
  have := h.trans (dvd_pow_self (a p) (by decide : (2 : ℕ) ≠ 0))
  omega

theorem exact_three (hp : p.Prime) (hl : 7 ≤ p) (he : a (p^2) = a p^2)
    (hn : ¬ Earlier (p^2)) : 8 * a p ≤ a (3*p) := by
  have ht : 3*p < p^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
  have hh := (price_margin hp hl ht hn).2.2 (exact_odd hp hl he)
  have ha := quot p 3
  rw [show a 3=4 by decide,Nat.mul_comm p 3] at ha
  omega

theorem triangle_loss (hp : p.Prime) (hl : 7 ≤ p) (he : a (p^2) = a p^2)
    (hn : ¬ Earlier (p^2)) (hx : p < 4*u) (hy : 12*(u*u) < p^2) :
    4*Q (3*u) (u*4) < 3*Q (3*u) 4 := by
  have hi := strict_index hx
  have hj := (exact_three hp hl he hn).trans_lt
    (strict_index (show 3*p < 12*u by omega))
  have hk := strict_index hy
  rw [he,sq] at hk
  have ha := Nat.mul_lt_mul_of_pos_left hi (positive (by omega : 0 < 12*u))
  have hb := Nat.mul_lt_mul_of_pos_right hj (positive hp.pos)
  have hc : 8*(a p*a p) < a (12*u)*a (4*u) := by
    rw [←Nat.mul_assoc]
    exact hb.trans ha
  apply Nat.lt_of_mul_lt_mul_right (a:=a (u*4)*a 4)
  rw [Nat.mul_assoc 4,←Nat.mul_assoc (Q _ _),quot,Nat.mul_comm (a (u*4)),
    Nat.mul_assoc 3 (Q _ _),←Nat.mul_assoc (Q _ _),quot]
  rw [show 3*u*(u*4) = 12*(u*u) by ring,show 3*u*4=12*u by ring,
    Nat.mul_comm u 4, show a 4=6 by decide]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.exact_odd
#print axioms A211384Rounding.LastFall.exact_three
#print axioms A211384Rounding.LastFall.triangle_loss
