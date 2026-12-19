import A211384Track22BendDivide

/-!
# Carrying an entire prime power back through a common deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem escape_power (hp : 1<p) (hr : 1<r) (hx : 1<x) (ht : IsPrime t)
    (hh : ¬t∣H p r x) (hd : t^k ∣ Q p (r*x)) :
    t^k*G p r x∣Q p x := by
  rw [←delete_quot hp hr hx] at hd
  have hh' := ((ht.coprime_of_not_dvd hh).pow_left k).dvd_of_dvd_mul_right hd
  have h₁ := Nat.mul_dvd_mul hh' (Nat.dvd_refl (G p r x))
  rw [deleted,G,residual_mul] at h₁
  exact h₁

theorem carry_power (hp : 0<p) (hq : 0<q) (hr : 0<r) (hx : 0<x)
    (hu : Nat.Coprime t (Q r (p*x))) (hv : Nat.Coprime t (Q r (q*x)))
    (hd : t^k∣lossDiv p q (r*x)) : t^k∣lossDiv p q x :=
  ((hu.mul_right hv).pow_left k).dvd_of_dvd_mul_left
    (Nat.dvd_trans hd (loss_delete hp hq hr hx))

theorem loss_increase (hp : 0<p) (hx : 0<x)
    (hl : Q p x≤Q p (q*x)) (ht : 1<t)
    (hd : t∣lossDiv p q x) : Q p x<Q p (q*x) := by
  apply Nat.lt_of_le_of_ne hl
  intro he
  rw [lossDiv,←he,residual,Nat.gcd_self,Nat.div_self (q_pos hp hx)] at hd
  have := Nat.eq_one_of_dvd_one hd
  omega

theorem Peak.carry (h : Peak p q (r*x)) (hr : IsPrime r) (hx : 1<x)
    (ht : 1<t) (hd : t∣lossDiv p q (r*x))
    (hu : Nat.Coprime t (Q r (p*x))) (hv : Nat.Coprime t (Q r (q*x))) :
    t∣lossDiv p q x ∧ Q p x<Q p (q*x) ∧ Q q x<Q q (p*x) := by
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hl := hr.large
  have he := (hu.mul_right hv).dvd_of_dvd_mul_left
    (Nat.dvd_trans hd (loss_delete (by omega : 0<p) (by omega : 0<q) (by omega : 0<r) (by omega : 0<x)))
  have hm := h.before p q x h.pair hx (Nat.mul_lt_mul_of_pos_left
    (lt_index hl (by omega)) (Nat.mul_pos (by omega) (by omega)))
  have h₁ := loss_increase (by omega) (by omega) hm ht he
  refine ⟨he,h₁,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=Q p x)
  rw [ratio_swap (by omega : 0<x),Nat.mul_comm (Q q x)]
  exact Nat.mul_lt_mul_of_pos_right h₁ (q_pos (by omega) (by omega))

end A211384Rounding
#print axioms A211384Rounding.escape_power
#print axioms A211384Rounding.carry_power
#print axioms A211384Rounding.loss_increase
#print axioms A211384Rounding.Peak.carry
