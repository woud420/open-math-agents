import A211384Track22BendEscape

/-!
# How the reduced denominator of a quotient comparison changes under deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem loss_common (hp : 0<p) (hz : 0<z) : lossDiv p q z∣G p q z := by
  refine Nat.dvd_gcd (residual_dvd ..) ((residual_spec (q_pos hp hz)).mpr ?_)
  rw [Nat.mul_comm,ratio_swap hz]
  exact Nat.dvd_mul_left ..

theorem loss_delete (hp : 0<p) (hq : 0<q) (hr : 0<r) (hx : 0<x) :
    lossDiv p q (r*x) ∣ Q r (p*x)*Q r (q*x)*lossDiv p q x := by
  have hl : Q p x∣lossDiv p q x*Q p (q*x) :=
    (residual_spec (q_pos hp hx)).mp (Nat.dvd_refl _)
  have h₁ : Q p (r*x)∣Q r (p*x)*Q p x := by
    rw [←ratio_swap hx]
    exact Nat.dvd_mul_right ..
  apply (residual_spec (q_pos hp (Nat.mul_pos hr hx))).mpr
  have h₂ := Nat.dvd_trans hl (Nat.mul_dvd_mul_left (lossDiv p q x)
    (cross_divides (p:=p) (r:=r) hx hq))
  apply Nat.dvd_trans h₁
  rw [Nat.mul_assoc (Q r (p*x)),Nat.mul_assoc (Q r (p*x)),
    Nat.mul_assoc (Q r (q*x)),Nat.mul_comm (Q r (q*x))]
  rw [Nat.mul_assoc (lossDiv p q x)]
  exact Nat.mul_dvd_mul_left _ h₂

theorem deleted_coprime (hp : 0<p) (hx : 0<x) :
    Nat.Coprime (deleted p r x) (deleted r p x) := by
  unfold deleted residual
  rw [Nat.gcd_comm (Q r x)]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (q_pos hp hx))

theorem reverse_coprime (hp : 1<p) (hr : 1<r) (hx : 1<x) (ht : IsPrime t)
    (hd : t∣deleted p r x) (hh : ¬t∣H p r x) : Nat.Coprime t (Q r (p*x)) := by
  rw [←delete_quot hr hp hx]
  apply Nat.Coprime.mul_right (coprime_sub hd (deleted_coprime (by omega) (by omega)))
  rw [H,Nat.mul_comm r p,L,Nat.lcm_comm]
  exact ht.coprime_of_not_dvd hh

end A211384Rounding
#print axioms A211384Rounding.loss_common
#print axioms A211384Rounding.loss_delete
#print axioms A211384Rounding.deleted_coprime
#print axioms A211384Rounding.reverse_coprime
