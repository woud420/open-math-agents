import A211384Track22FiniteTieFarPay

/-!
# Earlier triples with second prime at most 400
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_fifteen_small (h : Prior n) (ht : 200000000≤t) (hx : 0<x)
    (hn : 5*(t*x)<n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hi : p<q) (hj : q<r) (hy : 0<y) (hc : ThreePrimesOnly p q r y)
    (hl : 5*(t*x)<p*(q*(r*y))) (hd : p*(q*(r*y))≤6*(t*x)) (hv : q≤400) :
    Q 2 (15*x)*(p*(q*(r*y)))*modulus (p*(q*(r*y)))≤a (3*(t*x))*a (5*(t*x)) := by
  have hw := Nat.mul_le_mul_right (r*y) (Nat.mul_le_mul hp.large hq.large)
  rw [Nat.mul_assoc p q] at hw
  have h₁ := Nat.mul_le_mul_right (r*y) (Nat.mul_le_mul (by omega : p≤400) hv)
  rw [Nat.mul_assoc p q] at h₁
  by_cases hh : p=2 ∧ q=3 ∧ r=5
  · obtain ⟨rfl,rfl,rfl⟩ := hh
    have ha := h.tie_fifteen_pay ht hx hl (by omega : 2*(3*(5*y))≤160000*(3*y)) (by omega)
    have hb := small_mod_three twoPrime threePrime fivePrime hy hc
    have hc' := h.product (by decide : 0<2) (by decide : 0<3) (by omega : 1<4*y)
      (.inr (by decide)) (by omega)
    have he := Nat.le_trans (Nat.mul_le_mul (term_mono (by omega : 2*(3*y)≤2*(4*y)))
        (term_mono (by omega : 2*(5*y)≤3*(4*y))))
      (Nat.le_trans hc' (Nat.mul_le_mul (term_mono (by omega : 2*(3*(4*y))≤5*(t*x)))
        (term_mono (by omega : 4*y≤5*y))))
    rw [Nat.mul_comm (Q .. * _)]
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<5*y))
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))
    rw [Nat.mul_assoc (a (3*(5*y)))] at hb
    rw [Nat.mul_assoc (a _)]
    exact Nat.le_trans hb (Nat.mul_le_mul (term_mono (by omega)) he)
  have ha := h.tie_fifteen_pay ht hx hl (by omega : p*(q*(r*y))≤160000*(r*y)) (by omega)
  rw [Nat.mul_comm (Q .. * _)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ ha)
  by_cases he : 5≤p
  · have hh' := Nat.mul_le_mul_right (q*(r*y)) he
    exact h.small_mod_high hp hq hr hy hi hj hc (by omega) (by omega) hn he
  have h₄ : p≠4 := by intro hh';subst p;have := hp.factors 2 (by decide);omega
  have := hp.large
  exact h.small_mod_low hp hq hr hy hi hj hc (by omega) (by omega) hn (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_fifteen_small
