import A211384Track22FiniteCornerWeight

/-!
# The earlier modulus cannot have exactly three distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.corner_triple (h : Prior n)
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r) (hl : p<q) (hk : q<r)
    (hx : 0<x) (hc : ThreePrimesOnly p q r x) (hn : 420*y<n) (hy : 6≤y)
    (hd : 231*y<p*(q*(r*x))) (he : p*(q*(r*x))≤420*y) :
    8*(p*(q*(r*x)))*modulus (p*(q*(r*x)))≤a (231*y)*a (165*y)*a (105*y) := by
  have ha := hp.large
  have h₁ := A211384Rounding.small_scale (Nat.mul_pos (by omega : 0<q) (Nat.mul_pos (by omega : 0<r) hx))
    ha (by omega : p*(q*(r*x))≤2*(231*y))
  have h₂ := corner_third (Nat.mul_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<r) hx))
    (by omega : 3≤q) (by rw [Nat.mul_left_comm];omega : q*(p*(r*x))≤3*(165*y))
  have h₃ := h.corner_weight ha hr hq hp hl hk hx hn hy hd he
  have h₄ := small_mod_three hp hq hr hx hc
  have h₅ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  have h₆ := Nat.mul_le_mul_left (120*(p*(q*(r*x)))) h₄
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
    (positive (Nat.mul_pos (by omega : 0<q) hx))
    (positive (Nat.mul_pos (by omega : 0<r) hx)))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<15)
  rw [show 120=15*8 by decide] at h₆ h₅
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₆
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅
      (by rw [show 15=3*5 by decide];exact Nat.le_of_eq (by ac_rfl)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.corner_triple
