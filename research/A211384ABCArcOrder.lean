import A211384WideArcCurve

/-!
# Consecutive exponents at the two half-indices

The exact tangent splits a single exponent obstruction into two.
The left endpoint gives e−1, after canceling a(p), and the right
endpoint gives e. Both imply order tests on arbitrary earlier terms.
-/

namespace A211384Bridge.Descent
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter
set_option maxHeartbeats 1600000

open A211384Wide

theorem endpoint_order {X c b m : ℕ} (hc : IsUnit (c : ZMod b))
    (hd : b ∣ c*(X^m-1)) (hx : 0<X) : orderOf (X:ZMod b) ∣ m := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ hx), Nat.cast_pow, Nat.cast_one] at hz
  rw [orderOf_dvd_iff_pow_eq_one]
  exact sub_eq_zero.mp (hc.mul_left_cancel (by simpa using hz))

theorem arc_orders {p j e Q : ℕ} (hp : 0<p) (he : 1≤e)
    (hl : Q*a (p*j)+2*a p=2*a p^e)
    (hr : Q*a (p*j+j)+2=2*a p^e) :
    (∀ d b : ℕ, d∣p*j → b∣a d → IsUnit ((2*a p:ℕ):ZMod b) →
      orderOf (a p:ZMod b) ∣ e-1) ∧
    (∀ d b : ℕ, d∣p*j+j → b∣a d → IsUnit (2:ZMod b) →
      orderOf (a p:ZMod b) ∣ e) := by
  have h₀ := pos p hp
  have h₁ : (2*a p)*(a p^(e-1)-1)=Q*a (p*j) := by
    rw [Nat.mul_sub,mul_one,mul_assoc,←pow_succ',Nat.sub_add_cancel he]
    omega
  have h₂ : 2*(a p^e-1)=Q*a (p*j+j) := by rw [Nat.mul_sub,mul_one];omega
  constructor
  · intro d b hd hb hu
    exact endpoint_order hu (h₁.symm ▸ dvd_mul_of_dvd_right (hb.trans (term_dvd hd)) Q) h₀
  · intro d b hd hb hu
    exact endpoint_order (c:=2) (by simpa using hu)
      (h₂.symm ▸ dvd_mul_of_dvd_right (hb.trans (term_dvd hd)) Q) h₀

#print axioms arc_orders
end A211384Bridge.Descent
